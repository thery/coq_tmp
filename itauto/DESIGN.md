# mitauto: itauto revisited in mathcomp style — design

Source read: the ITP 2021 paper (F. Besson, "Itauto: An Extensible Intuitionistic SAT Solver",
LIPIcs ITP 2021 paper 9) and the code of itauto, GitHub mirror
`proux01/itauto` (last commit 40b66e9, 1 March 2022; the upstream
gitlab.inria.fr/fbesson/itauto could not be cloned from here).  Citations
below are `file:line function` in that copy.

**Recent itauto.**  The reference is now itauto 9.1.0 (user clone
`~/git/itauto-rocq9.2`, ported to Rocq 9.2, installed as `Cdcl` on the
switch cyp92).  Compared with the 2022 copy, the solver itself
(`Formula.v`: `cnf`, `unit_propagation`, `case_split`, `prover_arrows`,
`prover`) is the same up to small changes (`prover` gains a flag `use_arrow`
to switch the implication rule off, a failure `InternalError` is added;
checked by comparing the bodies); the other changes are:
* the syntax, literals and clauses moved out of `Formula.v` into
  `Syntax.v` (`HCons`, `LForm`), `Lit.v`, `Clause.v`, `Lib.v`;
* more boolean operators (`if then else`, `@eq bool`, `Bool.eqb`, `negb`)
  in the reification and its semantics (`eval_ite`, `eval_bprop`);
* the classical axiom is used only under the flag `Itauto Classic`
  (`Ctauto.v`), otherwise itauto is purely intuitionistic;
* a new, stand-alone file `CnfSolver.v` (not used by the solver nor the
  plugin): it proves, by Davis-Putnam variable elimination (`Elim.elim`,
  `resolve_all`), that for clauses written "negative literals first"
  (`wf`), classical (boolean) validity implies intuitionistic validity
  (`eval_clause_classic`).  This is a metatheorem behind the clause
  reading, not an algorithm the tactic runs.
None of this changes the design below: the line numbers keep pointing
to the 2022 copy.  Timings will be against the installed itauto on cyp92.

## 1. What itauto proves

* **Soundness only.**  The main theorem is
  `theories/Formula.v:11275 hcons_tauto_prover_correct`: if the reflexive
  run of the solver on the reified goal returns `true`, the goal holds.
  It rests on `Formula.v:10689 prover_formula_correct` and on the notion
  `Formula.v:8475 sound_prover`.
* **No completeness.**  Neither the paper nor the code claims that the
  solver proves every intuitionistic tautology.  The search runs on fuel
  "computed (without proof) from the size of the formula" (paper, 2.7;
  `src/cdcl.ml:1111 run_prover`: 10 times the number of atoms).  Whether
  the search itself is complete for intuitionistic logic is not settled
  here.
* **Axioms**: only those of the primitive 63-bit integers (paper, 3).

## 2. The parts of itauto

| Part | What it does | Where |
|---|---|---|
| Syntax | n-ary formulas `LFF`, `LAT i`, `LOP AND/OR [..]`, `LIMPL [..] f`; every sub-formula carries a unique integer id and an `is_dec` flag (hash-consing) | `Formula.v:117 HCons`, `:225 LForm` |
| Flattening | `(a∧b)∧c` becomes `∧[a;b;c]`, `a→(b→c)` becomes `[a;b]→c` | `Formula.v:362 nform`, `:376 lform` |
| Hash-consing check | the map id → formula is rebuilt in Rocq and checked against the formula | `Formula.v:10740 hcons`, `:1452 chkHc`, `:1520 has_form` |
| Introduction | the goal `f1→..→fn→g` gives hypotheses `f1..fn`; if `g` is decidable, `¬g` becomes a hypothesis too and the goal becomes False | `Formula.v:3400 intro_impl`, `:3434 intro_state` |
| Clausal form | Tseitin/Plaisted-Greenbaum: one clause set per sub-formula and polarity, memoised by id; a clause `[Neg a; Neg b; Pos c; Pos d]` means `a → b → c ∨ d`, so clauses are intuitionistically meaningful | `Formula.v:2635 cnf` |
| Implication clauses | `(a→b)→c` cannot be made flat unless `a` is decidable or the goal is False; such formulas are kept aside in the field `arrows` | `Formula.v:2635 cnf` (the `LIMPL` case) |
| Unit propagation | lazy, with two watched literals per clause, clauses stored in Patricia trees | `Formula.v:812 watched_clause`, `:850 WMap`, `:3266 reduce`, `:3596 unit_propagation` |
| Case split | on a clause that is a real disjunction: any clause if the goal is False, otherwise only clauses whose negative literals are decidable | `Formula.v:8088 find_split`, `:8546 case_split` |
| Backjumping | every unit and clause carries the set of decision literals it depends on; a branch that did not use its decision literal closes the whole split | `Formula.v:8546 case_split` (`Backjump`) |
| Arrows | when nothing else applies, try to prove the premise→conclusion of a kept implication, in a sub-search; on success add it as a unit | `Formula.v:8632 prover_arrows` |
| Theory | at a stuck leaf, hand the atoms of the leaf to a theory; the theory returns a valid clause that is added | `Formula.v:2359 Thy`, `:9562 run_thy_prover` |
| Main loop | unit propagation; split; arrows; theory; repeat, on fuel | `Formula.v:9851 prover` |
| Hybrid reflection | the verified solver is extracted to OCaml and run inside Rocq's tactic engine, where the theory is a user tactic (lia, congruence, ...); the clauses it proves are asserted as hypotheses (only the needed ones, read from the proof term), then the goal is closed by `vm_compute` of the same solver with the empty theory | `theories/Prover.v` (extraction), `src/cdcl.ml:1220 collect_conflict_clauses`, `:1284 assert_conflict_clauses`, `theories/Itauto.v vitautog, itauto` |
| Reification | OCaml; decidable atoms found by type classes (`DecP1`, `DecP2`, ...); boolean formulas under `is_true` reified in a separate boolean language | `src/cdcl.ml:460 reify_formula`, `theories/ReifClasses.v`, `Formula.v BForm` |

Size, for orientation only: `Formula.v` is 11306 lines, plus 8300 lines of
Patricia trees and 1400 lines of OCaml plugin.

## 3. Proposed mathcomp design

Goal: the same algorithm, written so that each piece can be read on its
own.  Principles: seq/ssrbool/eqtype from mathcomp boot, boolean
functions with `reflect` lemmas where a property is tested, ssreflect
tactic style, one-sentence comment on each lemma, Elpi for everything
outside the kernel.  No OCaml plugin, no extraction.  The solver is
parametrised by its numbers (section 4): on `nat` it uses no axiom, on
primitive integers only their axioms, as itauto.

**Formulas as a table (replaces hash-consing).**  The Elpi reifier
outputs the goal as a table `seq node`, where a node points only to
earlier nodes:

    Inductive node := NFF | NAt of nat | NAnd of seq nat | NOr of seq nat
                    | NImp of seq nat & nat.

Shared sub-formulas are shared entries, so equality of sub-formulas is
equality of indices, as with itauto's ids.  The semantics is a fold that
gives the meaning of every node from the meanings of the earlier ones (no
induction on a depth measure, no `has_form`, no `chkHc`): if the reifier
fails to share, only speed is lost, never soundness.  Checked sketch:

    Definition sem_node (ps : seq Prop) (n : node) : Prop :=
      let p i := nth False ps i in
      match n with
      | NFF => False
      | NAt a => env a
      | NAnd l => foldr (fun i P => p i /\ P) True l
      | NOr l => foldr (fun i P => p i \/ P) False l
      | NImp l r => foldr (fun i P => p i -> P) (p r) l
      end.
    Definition sem (t : seq node) : seq Prop :=
      foldl (fun ps n => rcons ps (sem_node ps n)) [::] t.

Before (itauto): `LForm` nested under the `HCons.t` record, the
`depth`/`max_list` measure and `Formula.v:280 form_ind` (40 lines) to get an
induction principle, then `chkHc` and `has_form` with their uniqueness
lemma to trust the ids.  After: the table and `sem` above; nothing to
check.

**Literals and clauses.**  `Variant lit := Pos of nat | Neg of nat` with
an eqType/countType instance (checked); a clause is `seq lit` with
itauto's meaning (`Neg a` is `a ->`, `Pos a` is `a \/`).  Decidability is
a `seq bool` (one flag per node, computed from the atom flags), not a
field stored in every formula.

**Solver state.**  A record with: the assignment (`seq (option bool)`
indexed by node), the stack of units to propagate, the clauses
(`seq (seq lit)`), the kept implications, the memo of clausified nodes.
Each part is behind a few functions with a `reflect`/spec lemma, so that
it can later be replaced by a faster structure (primitive arrays, as
itauto's paper suggests in its conclusion) without touching the proofs
of the solver.

**Backjumping (kept).**  As in itauto (Formula.v Annot.t, case_split),
each unit carries the set of decision literals it depends on, and the
search returns `Valid d`, d the decision literals its proof uses.  The
meaning of `Valid d` is one statement: the units (each true when its
dependencies are) and the literals of d prove the goal.  A branch on
literal l whose result d does not contain l proves the goal by itself,
so the other branches are skipped; this needs no extra proof, because a
unit that depends on itself is always valid.  A full split returns the
clause dependencies and the branch dependencies minus their literal;
an implication proved in a sub-search returns its dependencies minus
its premises.  The top level accepts only `Valid [::]`.

**Soundness.**  One meaning `[[st]]` of a state (all units and clauses
hold), and for each step one lemma of the form used by itauto (paper,
3.3): `([[step st]] -> g) -> [[st]] -> g`.  The final theorem: if the
solver returns `Valid` on the table of a goal, the goal holds.

**Theory interface (kept explicit).**  The solver result is

    Variant result := Valid | Stuck of seq lit | OutOfFuel.

`Stuck leaf` gives the literals of a branch that propositional reasoning
cannot close (as `Formula.v generate_conflict_clause`).  Two kinds of
theories plug in:
* a reflexive theory: a Gallina function `seq node -> seq lit -> option
  (seq lit)` with a soundness lemma (itauto's `Thy`, minus the hash-cons
  map: theory clauses only use existing nodes);
* a tactic theory (lia, congruence, ...), driven by an Elpi loop instead of
  itauto's extracted OCaml: run the solver with `vm_compute`; if it is
  `Stuck leaf`, build the goal "leaf hypotheses ⊢ disjunction of leaf
  conclusions", call the user tactic, keep only the hypotheses its proof
  term uses, assert the clause, re-run.  The last run, with the empty
  theory, is the proof, exactly as in itauto.  Difference: each round
  re-runs the solver from the start; its cost will be measured.

**Reification in Elpi.**  Walks the goal, maps each sub-formula to a
table index (sharing by syntactic equality), atoms to an environment
`seq Prop`; `is_true b` atoms and `x = y` at an eqType are marked
decidable (proved by `b || ~~ b` and `eqP`), other decidable atoms
through a small class as in itauto.  Ideas taken from
`meson/nanocheck/rocq-terms.elpi` (Rocq lists/nats of Elpi data) are
copied, without depending on meson.

## 4. Kept, simplified, dropped

**Kept**: the n-ary syntax and flattening; clausal form by polarity with
memo; the introduction rule with the decidable-goal twist; the
intuitionistic reading of clauses; the case-split restriction; the
implication clauses and `prover_arrows`; the fuel; theory clauses learnt
at stuck leaves; the final reflexive run with asserted theory clauses.

**Simplified**: hash-consing (table indices, nothing to check);
Patricia trees (seq behind small interfaces); the OCaml plugin and
extraction (Elpi reifier and Elpi driver loop); the 6-part
`sound_prover` (one meaning of the state, one lemma per step).

**Kept as well**: backjumping with dependency sets on units (not on
clauses: clauses are not learnt during the search, so they hold without
dependencies).

**Dropped in the first version** (each can come back later if a
measurement asks for it): the two-watched-literal indexing (unit propagation by a
plain scan); the boolean sub-language `BForm` (`a && b` under `is_true`
stays an atom at first; later done, BoolForm.v); proof-term minimisation
of theory clauses (done since, section 8.1); the `native_compute` variant
(not possible on our switch: `native_compute` is disabled at configure
time, it falls back to `vm_compute`); the Nelson-Oppen glue (`src/no.ml`,
`NOlia.v`: done since in its simplest form, section 8.3) and the lia/Zify
glue (`ZifyInt.v`).

**Numbers and maps: one interface, two instances (done).**  `Num.v`
states the interface `NUM`: keys with a decidable equality, the
conversions `key_of`/`nat_of` with a test `small` (the keys up to a
small number are exact), and finite maps (`find`, `upd`, `union`,
`is_empty`), each with a specification lemma.  `Solver.v` is a functor
`Make (N : NUM)`: during the search the nodes are named by keys, the
table and its decidability flags are maps built once by `solve`, and the
result is given back on node numbers for the tactic.  The proofs use
only the specification lemmas.

1. `NatNum` (`Num.v`): keys are `nat`, maps are the binary tries of
   `Trie.v`.  `Print Assumptions` of `solve_sound`: closed.
2. `IntNum` (`NumInt.v`): keys are `PrimInt63` ints (one-step
   comparison), the same tries walked with `lsr`/`land`; every
   operation is proved equal to its `nat` counterpart through `to_nat`.
   `Print Assumptions`: the primitive-integer axioms (`Uint63Axioms`),
   as in itauto.  The tactic `mitauto` uses this instance.

The units and the dependency sets are still lists (the search compares
literals with the key equality, in one step for `IntNum`).  Timings in
TRIED.md.

## 5. How "cleaner" will be judged

By reading, not by counting lines: for each part above, the README will
show the itauto excerpt and ours side by side (as for `form_ind` vs
`sem`).  Also checked: `Print Assumptions` of the final theorem is empty for `NatNum` and only
the primitive-integer axioms for `IntNum` (tests/Instances.v);
every main lemma has a one-sentence comment matching its statement.
Speed is measured, not assumed: itauto's propositional test goals and
pigeon-hole for small n, timed against `tauto` (itauto itself is not
installed in the switch, so no direct timing against it).

## 6. A tiny worked example (for the later page)

The paper's Example 3, with our table.

    Lemma ex (a b c : Prop) : (a -> b /\ c) -> b \/ (a -> c).

Atoms a, b, c are not decidable.  Table:

| node | entry | meaning |
|---|---|---|
| 0 | `NAt 0` | a |
| 1 | `NAt 1` | b |
| 2 | `NAt 2` | c |
| 3 | `NAnd [1;2]` | b ∧ c |
| 4 | `NImp [0] 3` | a → b ∧ c |
| 5 | `NImp [0] 2` | a → c |
| 6 | `NOr [1;5]` | b ∨ (a → c) |
| 7 | `NImp [4] 6` | the goal |

*Introduction.*  Goal 7 gives hypothesis `4` and goal `6` (6 is not
decidable, so no reasoning by contradiction).

*Clauses* (written as implications):

    C1: 4 → 0 → 3      (4 used positively: a → b∧c)
    C2: 3 → 1          (3 positive: b∧c gives b)
    C3: 3 → 2          (                    and c)
    C4: 1 → 6          (6 negative, i.e. to prove: b gives 6)
    C5: 5 → 6          (                       a→c gives 6)
    C6: 2 → 5          (5 to prove: c gives a→c)

Node 5 = a → c cannot become a flat clause (a is not decidable), so it is
kept as an implication to try later.

*Search.*
1. Unit 4.  Propagation: C1 becomes `0 → 3`.  Nothing else.
2. Case split: no clause is allowed (every clause has a negative literal
   on a non-decidable node and the goal is not False).
3. Implications: try 5 = a → c.  Sub-search with unit 0, goal 2:
   C1 gives 3, C2 gives 1, C3 gives 2: goal reached.  So 5 holds; add
   unit 5.
4. Propagation: C5 gives 6, the goal.  Valid.

With a decidable atom the case split appears, e.g.
`forall (x : bool) (P : Prop), (x -> P) -> (~~ x -> P) -> P`: `x` is
decidable, so the split on `x ∨ ¬x` is allowed and each branch closes by
propagation.

## 7. Later phases (not now)

Page: the example above, run step by step.  Then: faster state structures, reflexive theories (e.g. a
boolean or congruence checker), the tactic loop with lia/congruence on
the paper's Examples 1 and 2.  An Elpi copy of the search could serve as
a fast untrusted oracle, but itauto's point, kept here, is that the same
verified solver runs in the search and in the proof.

## 8. Theory features (branch itauto-feat)

The theory side and the tactic, after the first version.  Each part is
measured on the theory set `bench/thy` (45 goals: the paper's examples,
the goals of itauto's test-suite arith.v that `mitauto` can state, and
families of our own; README there); figures in TRIED.md.

**8.1 Theory clause minimisation (done).**  At a stuck leaf with atoms
A1 .. An true and B1 .. Bk to prove, the tactic used to add the whole
clause `A1 -> .. -> An -> B1 \/ .. \/ Bk` once the theory had proved it.
Now (src/theory.elpi) the clause is proved in a separate goal, and only
the Ai whose hypothesis occurs in the proof term are kept (itauto,
cdcl.ml `find_unsat_core`, `reduce_proof`: the same reading of the
proof term).  In Elpi this needs no de Bruijn bookkeeping: the proof
starts with `fun a1 .. an =>`, and a binder is unused exactly when its
body unifies with a term that does not depend on it (`core`); the
proof of the smaller clause is the same body under the kept binders.
On the conclusion side the theory is tried on False, then on each Bi,
then on their disjunction, and the first conclusion proved is kept (the
opposite order, disjunction first, gave more clauses: TRIED.md).
itauto keeps all the Bi, except when all of them are decidable, where
it proves `A1 -> .. -> ~B1 -> .. -> ~Bk -> False` and minimises them as
premises; our atoms of a theory are not decidable for the solver (only
bool atoms are; with 8.4 an atom with an instance is tied to a bool
atom, but the theory still sees the Prop atom), so the conclusions are
not minimised that way.

Why it matters: the atoms true at a leaf include the propositional
decisions taken on the way (in Example 2 of the paper, `p` or `q`); a
clause that mentions them closes only its own branch, so every branch
went to the theory.  Without them one clause closes all the branches
(Example 2: 2 clauses before, 1 now; the family `splitK`, k binary
case splits the theory does not need: 5 clauses for k = 2 and 41 for
k = 4 before, 1 now).

Nothing of this is trusted: the clause is a hypothesis
`h : itp_clause C` of the goal, given by `(fun h => _) Q` with Q the
reduced proof, not type-checked at tactic time; the kernel checks Q
at Qed.

**8.2 One theory loop, the goal read once (done).**  The loop was in
Ltac: read the goal into a table, try to close it (one VM run of the
solver), else ask for the leaf (a second VM run), prove the clause, add
it as a hypothesis, and read everything again.  Now the loop is one Elpi
call (`elpi mitauto run`, Tactic.v `rounds`): the goal is read once; each
round runs the solver once (`vm.norm`); a stuck leaf gives a clause C,
which is read into the same table (only its new nodes) and becomes one
more premise of the goal node, `C -> F`.  The proofs of the clauses
are collected and given at the end: the goal F is proved by
`itp_use .. X Qk .. Q1 H1 .. Hn`, X the marked goal of the last table.
The clauses are no longer hypotheses of the context, so the marker
`itp_clause` and the clearing of earlier clauses before a theory call
are gone, and so are the re-reading helpers (`drop-hyps`, `lams`).

The last run has already shown `solve T N = Valid [::]`, so the final
cast is not checked again at tactic time: `itp_close` (Ltac2) builds
`solve_sound .. (erefl <: solve T N = Valid [::])` with the VM casts
and gives it unchecked (`Std.vm_cast_no_check`); the kernel checks both
casts at Qed, as before.  A wrong table is caught at Qed, not earlier
(tested: `Fail mitauto` on `a -> b`, and an unchecked close on an invalid
goal is rejected at Qed).

Runs of the solver at tactic time, for k theory clauses: 2k + 1 before,
k + 1 now.

**8.3 Theory combination (done, simplest scheme).**  itauto's `smt` is
`itauto (no ZarithThy congruence lia)`: the theory given to the solver
is itself a combination of lia and congruence (no.ml).  Ours is the same
shape: `mitauto_no t1 with t2` (src/No.v, no.elpi) is a theory for `mitauto`, and
`mitauto_smt` is `mitauto (mitauto_no lia with congruence)`.  On a leaf clause:

1. t1 or t2 alone, if one of them proves it;
2. the shared terms: an argument of an arithmetic type under a foreign
   function (`f (m + n)`: `m + n`), a foreign term under an arithmetic
   operator or relation (`2 * f n`: `f n`); the arithmetic operators are
   a fixed list, those of zify on Z and nat (`arith-head`), where itauto
   asks zify's classes;
3. while neither proves the goal, an equality `a = b` between two shared
   terms of the same type, proved by t1 or t2, is added for both, and 1
   is tried again (itauto, no.ml `no_tacs`).

Differences with itauto: no purification (itauto names each shared
term by a `set` first, so that congruence and lia see variables): the
equalities are stated on the terms themselves, which lia treats as
atoms anyway; every pair is a candidate (no ordering); the equalities
are not hypotheses of the goal but premises `E1 -> .. -> Ek -> goal` of
the next call, so the whole combination stays in the context of the
leaf, and the proof is the last tactic proof applied to the proofs of
the equalities.  Nothing is trusted: each step is a proof by t1 or t2.

**8.4 Decidable atoms through a class (done).**  itauto marks an atom
decidable when a type-class instance says so (ReifClasses.v, `DecP0` ..
`DecP2`); the solver may then split on it and prove it by
contradiction.  Ours (src/Dec.v, dec.elpi) needs no change of the
solver or of the table: the class `MitautoDec P` gives a boolean
`mitauto_decide P` with `reflect P (mitauto_decide P)`, and the reader
of `mitauto` (one Elpi call with the reading, `with-facts` in Tactic.v)
adds for each atom of the goal and of its
hypotheses with an instance the fact `(P -> mitauto_decide P) /\ (mitauto_decide
P -> P)`, all of them as one premise of the goal.  A premise, not a hypothesis: the
theory runs in the context of the goal and would work on it at each
call.  The booleans `mitauto_decide P` are left out of the leaves given to
the theory: the leaf has P itself.  The solver sees `is_true
(mitauto_decide P)` as a decidable atom tied to P by two clauses.
Instances: equality on any eqType (`eqP`), `le`/`lt` on nat (Dec.v);
equality and the four comparisons on Z (DecZ.v, loaded by the user,
so that Tactic.v does not depend on ZArith).  An atom whose instance
search leaves an evar (a variable `p : Prop`) gets no fact.  Not done:
the `native_compute` variant (section 4), not possible on our switch.
The boolean operators are read as connectives in the same call
(bool.elpi, BoolForm.v): the goal and the hypotheses are rewritten,
`is_true (a && b)` into `is_true a /\ is_true b` and so on, with a proof
of the equivalence (itauto, Formula.v to_formula).  They were first
facts (`a && b -> a`, ...) added as a premise; the facts gave 784
clauses on bsat16 instead of 56 (bench/gap/REPORT.md).  An Elpi call
costs a translation of the goal's context, 0.5 s on sat4_10_1 (40 hypotheses; measured with an
Elpi tactic that does nothing), so `mitauto` makes one call instead of
three (itp_dec, itp_bool, then the run).
