# meson: a MESON-style tactic for propositional logic, checked by reflection

`meson` proves propositional goals stated in `Prop`, in classical logic.
It follows the MESON procedure of HOL Light (model elimination on the
clausal form of the negated goal, with iterative deepening). The search
is done in Elpi and produces a certificate; the certificate is checked in
Rocq by computation, so nothing in the search has to be trusted.

## Scope of this version

- Propositional logic only: the connectives are `/\`, `\/`, `->`, `~`,
  `<->`, `True`, `False`. Every other subterm of type `Prop`
  (`P`, `x \in s`, `m < n`, `a = b`, `forall x, P x`, ...) is an opaque atom;
  two atoms are the same when they are syntactically equal (or
  convertible, with the option `Meson Conversion "unification"`, the
  default, below).
- Classical logic: every proof uses the axiom
  `Classical_Prop.classic : forall P : Prop, P \/ ~ P` and nothing else
  (`Print Assumptions` shows exactly this axiom).
- No quantifier reasoning, no equality reasoning, no use of the
  decidability of atoms.

## Usage

```
From Meson Require Import Meson.

Lemma peirce (p q : Prop) : ((p -> q) -> p) -> p.
Proof. by meson. Qed.

Lemma ex (x : nat) (s1 s2 : seq nat) :
  (x \in s1 -> x \in s2) -> ~ x \in s2 -> ~ x \in s1.
Proof. meson. Qed.
```

`meson` first does `intros`, then uses the goal and all the hypotheses
whose type is in `Prop`. When no proof is found it fails with
`meson: no proof found up to depth 100` (100 is the bound on the number of
subgoals in the iterative deepening).

`meson_split n` first splits the disjunctions of the hypotheses by case
analysis, as HOL Light's SPLIT_TAC does before MESON: it refutes the goal
(`NNPP`), puts the hypotheses in negation normal form at the top
(conjunctions split, implications and negated conjunctions turned into
disjunctions with the lemmas of `Classical_Prop`), splits the first
disjunction, at most `n` times along a branch, and calls `meson` on each
case. `meson_split` is `meson_split 8` (HOL Light's `meson_split_limit`).
These are ordinary proof steps: the checker is the same.

Build with `make` (it uses `rocq makefile` and `_RocqProject`).

## Benchmark

`sh bench/run.sh` (from this directory) rebuilds and runs `tauto`,
`intuition`, `firstorder`, classical `tauto` and `meson` on 55
propositional problems: Pelletier's problems 1-17 and 11 goals with
mathcomp atoms (`bench/Problems.v`), the 25 propositional problems of
Metis (`bench/Metis.v`, translated by `bench/metis2rocq.ml`) and the 2
lemmas of mathcomp boot that are propositional tautologies (`bench/Boot.v`,
found by `bench/BootScan.v`). It runs 3 times (`RUNS=1` for one run,
`TACTICS="meson"` for some tactics only) and prints tables of medians:
summary per family, time of each attempt, time of `Qed`, size of the
proof term (`bench/TermSize.v`) and axioms of each solved problem, and
for `meson` the number of clauses and the size of the certificate
(`bench/MesonInfo.v`). The last measured tables are in
[BENCH.md](BENCH.md); `bench/LEVEL2.md` lists lemmas of mathcomp boot
for a future first-order bench. A definitional clausal form (commit
f56795b) was tried and reverted; the refinements of the search taken
from HOL Light and the lemmas (Design) bring p12 from 2.5 s to 0.2 s.
Case splits inside the checker (commit 95c64a5) made it slower on this
bench and were reverted (BENCH.md).

## Design

**Trusted part** ([MesonCore.v](MesonCore.v)). A formula `form` has atoms
`FAtom i`, where `i` is an index in an environment `env : seq Prop`, and
the constructors `FTop`, `FBot`, `FAnd`, `FOr`, `FImp`; `~ A` and `A <-> B`
are reified as `A -> False` and `(A -> B) /\ (B -> A)`, which are their
definitions in Rocq. `fsem env f : Prop` is its meaning. `cnf p f`
computes clauses (lists of signed atoms) for `f` with polarity `p`, by
negation normal form and distribution in one pass. The checker `mcheck`
takes `cnf false f`, the clauses of the negated goal, and a certificate.
The only theorem used by the tactic is

```
Theorem meson_sound env f k ts : mcheck f k ts = true -> fsem env f.
```

**Certificate.** A connection tableau, that is a model elimination proof
written as a tree: `k` is the start clause, and each of its literals is
refuted by a `cert`: `Red` (reduction: the complementary literal is on the
path from the root) or `Ext k' ts` (extension with clause `k'`: the other
literals of `k'` are refuted by `ts`, with the current literal added to
the path). The literals of a clause are refuted from left to right and
the complement of each refuted literal is added to the path of the next
ones: it is a lemma, so `Red` also closes a literal refuted before (lemmas
as in Otten's leanCoP). This is the proof object MESON builds anyway, so the search
only has to record its steps, and the checker is a direct structural
recursion. A resolution refutation would need a separate translation
from the tableau.

**Soundness proof.** Assume `~ fsem env f` (case analysis with `classic`).
Then all clauses of `cnf false f` hold (`cnf_sound`, which also uses
`classic` for the negated connectives). A tableau node for a literal that
holds, under a path of literals that hold, gives `False` (`check_sound`,
by mutual induction on certificates; for a lemma, `classic` on the
refuted literal). The start clause holds, so one of
its literals holds, hence `False`.

**Untrusted part** ([Meson.v](Meson.v), in Elpi). Reification of the goal
and the hypotheses into a formula and a list of atoms; the clauses are
computed by evaluating `cnf false f` with `vm_compute`, so the search
works on exactly the clauses the checker uses. Tautologies, repeated and
subsumed clauses are left out of the search (as `simpcnf` does in
Harrison's book); they stay in the clause list, the certificate just does
not use them. The search is model elimination as in J. Harrison,
*Handbook of Practical Logic and Automated Reasoning*, section 3.15
(`mexpand`, `mexpands`, `puremeson`), and HOL Light's `meson.ml`: clauses
are used as contrapositive rules, the search starts from the clauses with
negative literals only, reduction is tried before extension, a
contrapositive is not used when one of its new subgoals is already on the
path (`checkan` in `meson.ml`), the bound is the number of subgoals and is
split between the two halves of a list of subgoals (Harrison's divide and
conquer), lemmas are used (a literal refuted at the left of a
subgoal, in the order of the checker, closes it by reduction), on
backtracking a new solution of a list of subgoals is kept only if it leaves more budget than the previous ones (`cacheconts` in
`meson.ml`), and iterative deepening goes up to 100.
The tactic then applies `meson_sound` and closes `mcheck f k ts = true` by
`vm_compute; reflexivity`; the kernel checks it again at `Qed` (VM cast).

## Level 2: first-order `meson [lem1; ...; lemn]`

[MesonFO.v](MesonFO.v), like HOL Light's `MESON[th1; th2]`:

```
From Meson Require Import MesonFO.

Lemma t3 (m n p : nat) : m <= n -> n <= p -> m <= p.
Proof. meson [leq_trans]. Qed.

Lemma t6 (T : Type) (P Q : T -> Prop) :
  (exists x, P x) -> (forall x, P x -> Q x) -> exists x, Q x.
Proof. meson []. Qed.
```

`meson [lem1; ...; lemn]` proves the goal from the lemmas (any terms) and
the hypotheses in `Prop`. A lemma or hypothesis is read as
`forall x1 .. xn, A1 -> .. -> Am -> B` (variables and premises in any
order), with propositional structure (as in level 1) over atoms that may
contain the variables; a premise `exists z, C z` gives a variable z. The
goal is first introduced (`intros`); existential hypotheses at the top are
eliminated (`destruct`); an existential goal `exists x, P x` is refuted
(`NNPP`), giving the hypothesis `~ exists x, P x`, that is
`forall x, ~ P x`. A premise that is a universal, or an atom that unfolds
to one (option `Meson Unfold` below: `{in D &, P}`, `A =i B`,
`transitive R`), is handled by Skolemization (next paragraph). Not
supported: existentials under a universal in a hypothesis
(`forall x, exists y, ..`, Skolemization would need choice), quantifiers
elsewhere (they are atoms, except for the unfolding below). Equality is
an atom in the first search; the equality axioms are added in a second
search when it fails (option `Meson Equality`, below).

**Universals in premises.** The clausal form of a premise
`forall y, P y` needs a Skolem function (Harrison's Handbook, section
3.6; HOL Light's MESON Skolemizes every statement). Two rules, in
[MesonFO.v](MesonFO.v):
- definitions: a premise A of a lemma or hypothesis that is a universal,
  or an atom whose unfolding is one, gets the statement
  `forall ps, B -> A` (B: A unfolded, ps: the variables of the statement
  that occur in A), proved by `fun ps h => h` (Rocq checks the
  conversion). This is what HOL Light's MESON gets when the definition is
  given as a theorem (`MESON[injective]`). The lemma itself is not
  changed: the atom A links it to the definition (a first version that
  Skolemized the premises inside the lemmas needed 17255 inference steps
  on `path.path_filter` of the bench, this one 3595);
- Skolemization, of these definitions only: the universals of B in
  negative position are replaced by Skolem terms `sk ps` (`sk` is a
  variable of the Elpi context, with type `forall ps, T`).

No choice axiom is needed: the instances used by the proof are ground, so
each Skolem term `sk ts` of an instance is replaced by a new variable y.
When the context has a variable x of its type, y comes from
`meson_skolem_in : (forall y, (P y -> forall z, P z) -> G) -> G` (given
x; the drinker's paradox, proved from `classic`): one case, with the
hypothesis `P y -> forall z, P z`, the instance of the Skolemized
definition used by the search. Otherwise (the type may be empty) a case
split (`meson_skolem : ((forall y, P y) -> G) -> (forall y, ~ P y -> G)
-> G`): either the premise holds, and the instances where `sk ts` occurs
are left out, or `~ P y` for some `y`, which replaces `sk ts`. The
propositional meson then runs on each case (the proof is copied in each
case: the largest proofs of the bench are those with such splits). The checker
(`MesonCore.v`) and `meson_sound` are unchanged; `Print Assumptions`
still shows `classic` only. A Skolem term facing another variable, a
constructor or an inductive type at the same place (under variables,
constructors and inductive types) cannot be converted to it: Rocq's
unification is not called then (on `fingraph.finv_f_cycle` it took 7 s
per call to fail, unfolding `finv`). Examples k1, k2 in
`bench/FOExamples.v`.

### Options: unfolding, conversion, views, budget, equality

Four generic mechanisms and two bounds, each controlled by an ordinary Rocq option
declared in [Meson.v](Meson.v) (they can be `Local`, set in a section or
inside a proof), as `firstorder` is controlled by `Set Firstorder Depth`
and `Set Firstorder Solver`. None of them is trusted: they only change
what the search sees, and Rocq checks the result. No constant of a
library is named in the code.

- **`Meson Unfold`** (string, default `"all"`): the constants that may be
  unfolded. An atom whose head is such a constant and whose δ-head
  unfolding (then β-normalized) is a product is read as this product:
  `injective f`, `cancel f g`, `{subset A <= B}`, `{in D, P}`,
  `involutive f` through `cancel`. The value is `"all"` (every
  transparent constant), `"none"`, or names separated by spaces (only
  these; the unfolding stops at the first constant not allowed). It is
  used in two places:
  - a hypothesis or lemma whose conclusion (after its variables and
    premises) is such an atom gets a second reading with the conclusion
    unfolded, repeatedly: `can_inj : cancel f g -> injective f` is also
    `forall .. x1 x2, cancel f g -> f x1 = f x2 -> x1 = x2`. The proof
    of the second reading is the same term; Rocq checks the conversion
    when the instance is type-checked. An atom in a premise that unfolds
    to a universal gets a definition (Universals in premises, above);
    other atoms (under connectives) are not unfolded;
  - a goal that is such an atom is unfolded (a cast, checked by Rocq) and
    introduced, repeatedly.

  This is the δ-expansion that `intro` and `firstorder` do on the goal,
  made a parameter. CoqHammer's `sauto` has the same kind of parameter
  (`unfold: c1 .. cn`, "try unfolding the listed definitions", default
  none, `iff` and `not` always unfolded; https://coqhammer.github.io);
  HOL Light's MESON gets the effect when the definitions are given as
  theorems (`MESON[injective]`). The default is `"all"` here because a
  reading is added, never substituted: the atom stays available.
  Example (`bench/FOExamples.v`, u1 to u4): `involutive f -> f (f x) = x`
  is proved by `meson []` with `"all"` and with `"involutive cancel"`,
  not with `"none"` nor with `"cancel"`.
- **`Meson Conversion`** (string, default `"unification"`): how atoms are
  compared. `"syntactic"`: first-order unification (with curried
  applications: `?f x` unifies with `rot n x`, `?f := rot n`).
  `"unification"`: when this fails, Rocq's unification
  (`coq.unify-eq`: conversion, canonical structures) in the search, when
  one of the two atoms is ground (Rocq's unification of two open atoms ran
  for more than 20 min on one problem of the bench, and `timeout` did not
  stop it), and
  conversion in the propositional step (two convertible atoms get the
  same number in the environment of `meson_sound`; the kernel checks the
  conversion when the proof is type-checked). Matching with Rocq's
  unification has no other bound. A match is kept only when it leaves
  both atoms ground: Rocq may leave unknowns of its own in the atom (for
  `canLR`, the domain `?T` of `fun _ : ?T => t`), and Rocq-Elpi gives an
  unknown whose context was extended, `?e@{x := u}`, to Elpi as a
  unification variable applied to the term `u`. That is outside the
  pattern fragment that Elpi's unification handles, and Elpi does not fail
  then: it stops with an error ("Unification problem outside the pattern
  fragment"), which `try` does not catch. Before this check, meson stopped
  so on two goals of the held-out test (`perm.cast_perm_sym`,
  `morphism.mem_morphpre`). With it, the atoms of the search never hold
  such unknowns, and the open atom given to Rocq holds only the variables
  of the clauses. A match that would leave an unknown counts as no match.
  Examples (e1 to e3 in `bench/FOExamples.v`): they used to stop with
  this error; e2 and e3 are now proved, e1 fails (it needs the symmetry
  of `=`). We have not proved that no call to Rocq's unification can
  still give such a term back: none did on the two benches. The default is `"unification"` from the
  bench (BENCH2.md: 67 more problems, none lost, same mean time).
  Example (c1 to c4): `e1 = e2` for `e1 e2 : x = y` on `nat` from
  `eq_irrelevance` (stated on an `eqType`: `T := nat_eqType` is found by
  canonical structures), and `injective (f \o g)` (`(f \o g) x` is
  `f (g x)` by conversion only) are proved with `"unification"` only.
- **`Meson Views`** (bool, default on): a hypothesis or lemma whose
  conclusion is `reflect P b` (the inductive type
  `Corelib.Init.Datatypes.reflect`) gets a second reading with the
  conclusion `P <-> is_true b`; its proof is `meson_view _ _ (lem ..)`
  (`meson_view : reflect P b -> (P <-> is_true b)`, proved in
  [MesonFO.v](MesonFO.v)). Readings combine:
  `Equality.axiom e` unfolds to `forall x y, reflect (x = y) (e x y)`,
  then is read as an equivalence. Example (v1, v2): `x == y -> x = y`
  from `eqP` is proved with the option on, not with `Unset Meson Views`.

- **`Meson Budget`** (int, default 5000): the number of inference steps of
  one search (each attempt to close a literal by reduction or extension,
  each candidate clause tried, each call to Rocq's unification, each
  tableau whose instances are checked), in `meson` and in `meson [..]`.
  Past it the search stops and the tactic fails with `meson: search
  budget exhausted`. So meson stops by itself, whatever the goal; the
  result does not depend on the speed of the machine. On the bench, 5000
  steps take at most about 2.5 s (measured on `fintype.lshift_subproof`
  and `monoid.commgg`, which used to run until killed). Example (b1): the
  transitivity chain t7 fails with `Local Set Meson Budget 10`.

  Rocq's `timeout` is not a bound for meson: we saw `timeout 5` fail to
  stop it for minutes (bench, `monoid.commgg`, `fintype.lshift_subproof`).
  `timeout` raises an exception from a signal handler, and Rocq's
  unifier catches every exception in its canonical structure lookup
  (`pretyping/evarconv.ml`, `with _ -> Inr false`): when the signal comes
  there, the timeout is lost and the search goes on (our reading of the
  code, from a stack of the looping process). The budget is the
  bound; `timeout` is only a safety net.
- **`Meson Term Size`** (int, default 2000): in the first-order search, a
  literal whose atom has more nodes (after unification) is not refuted.
  The budget bounds the number of steps, this bounds the cost of one step:
  unification can make terms grow exponentially. On `eqtype.compareP`
  (from `sumboolP : reflect Q decQ` with `Q : Prop` a variable) each depth
  of the iterative deepening doubled the time (13 s at depth 22) before
  this bound; it now fails in 1.7 s. A slow failure of Rocq's unification
  (more than 5 ms) is also remembered for the rest of the search (the
  same problem comes back at each depth: `finset.bigcup_disjoint`, 5 s to
  0.9 s); fast ones are not: looking one up costs about 1 ms in Elpi. Example (s1): t7
  fails with `Local Set Meson Term Size 5`.

- **`Meson Equality`** (flag, on by default): equality reasoning as
  in HOL Light's MESON (`create_equality_axioms` in meson.ml): when `=`
  occurs in the statements, reflexivity `x = x`, the axiom `x = y -> x =
  z -> y = z` (symmetry and transitivity in one clause) and congruence
  axioms for the symbols that occur are added as ordinary lemmas, with
  their proof terms (`eq_refl`, `eq_ind`, `f_equal`), so the checker and
  `meson_sound` are unchanged. A congruence axiom is for one argument
  position of a symbol (constant, constructor, inductive type or variable
  of the context, with the number of arguments it has in the atoms):
  `forall a1 .. an y, aj = y -> f a1 .. an = f a1 .. y .. an`, or `.. ->
  P a1 .. an -> P a1 .. y .. an` for a predicate (`is_true` included);
  positions whose type is a sort or a proposition, and axioms that Rocq
  does not type-check (dependent positions), are left out. They are added
  only in a second search, when the first one, without them, fails: with
  them from the start, their clauses (the atom `x = y` matches every
  equation) use up the budget on problems solved without them (15 lost on
  the 392). The second search loses nothing, gains 30 on the 392 and 5 on
  the 333, and doubles the time of the failures where `=` occurs (no
  second search when it does not; BENCH2.md, Equality).
  Examples e1, q1, q2.

`Print Assumptions` on these examples shows `Classical_Prop.classic` only.

**Design.** By Herbrand's theorem a first-order refutation only uses
finitely many instances of the clauses. The search (Elpi) is the model
elimination of level 1 with unification: the variables of a lemma are
Elpi unification variables, renamed at each use of one of its clauses
(each clause is asserted as `pi x1 .. xn\ contra ...`). From the tableau
found it collects the instances used, `lem t1 .. tn`, and adds them to the
context as ordinary hypotheses: their proofs are applications of the
lemmas to the terms found (with `fun h => ..` for the premises and
`ex_intro` for the existential premises), type-checked by Rocq; an
instance that does not type-check is rejected and the search goes on.
The propositional `meson` then proves the goal from these ground
instances. So the certificate is the list of instances (terms) plus the
level-1 certificate, the checker is unchanged (`MesonCore.v`, no
unification in Rocq), and the soundness argument is the level-1 one:
`meson_sound`, axiom `Classical_Prop.classic` only.

The propositional search is done again on the ground instances: reusing
the first-order tableau would need the clause numbers and literal order of
`cnf` on the instances, which change when instantiation makes two
literals equal (`undup`). It is cheap: the instances are the ones needed.

Search, as in level 1 and HOL Light's `meson.ml`: start from the clauses
with negative literals only, reduction before extension (a reduction with
an identical literal is final, a reduction by unification can be undone
on backtracking), repetition check (`checkan`, with identity),
lemmas, Harrison's divide and conquer of the budget, iterative deepening up
to 100 subgoals. HOL Light's `cacheconts` is not used: it compares the
remaining budget and the instantiations; level 1 compared the budget only,
which is not enough with variables. HOL Light indexes the rules by
predicate symbol; atoms are compared up to conversion here, so every
candidate clause is tried (BENCH2.md, Budget cases).

Types may be empty in Rocq: a variable that the search leaves free gets
the value of a variable of the context of the same type; without one, the
instance is rejected (`bench/FOExamples.v`, t9).

**Bench.** `sh bench/run2.sh` runs `meson`, `firstorder` (without hints)
and `firstorder` with the core hints on the 392 lemmas of mathcomp boot
of `bench/LEVEL2.md` that are found, each from the lemmas its proof cites;
results in [BENCH2.md](BENCH2.md): with the default options meson solves
244 (214 without the equality axioms, 191 before universals in premises;
63 with unfolding, views, conversion and equality off), firstorder 34 (49
with hints); no attempt reaches the 5 s timeout. What is left of the 68
failures where a definition hides a `forall` (BENCH2.md, diagnosis):
equality 7 of 19 (pairs, rewriting inside functions), missing facts 22
(not given by the bench), budget 2 and out of reach 3 (BENCH2.md, Budget
cases), other 1.
On 333 problems of fingroup and poly (BENCH2.md; first a held-out set, no
longer strictly held out since they were run while universals in premises
was made) the defaults solve 204 (200 without the equality axioms, 197
before universals in premises; 36 with every option off),
firstorder 4 (8 with hints).
On the 100 first-order problems of Metis in the scope of level 2
(`bench/MetisFO.v`, translated by `bench/metis2rocq.ml`; option `METIS` of
`bench/run2.sh`) meson solves 29 and firstorder 15 (BENCH2.md, Metis'
first-order problems); every failure of meson there is the budget.
Options: `MESON_OPTS`, `MD`, `MC_REQUIRE`, `PROOFS`, `FIRSTORDER` (header
of `bench/run2.sh`).
Several configurations in one run: `sh bench/run2multi.sh` (configurations
in `bench/configs2.txt`; the libraries are loaded once per file instead of
once per configuration: the 5 configurations on the 333 in 13 min,
with the same results as 5 separate runs).

## Design and cleanliness (2026-12-17)

Lines of code (with comments):

| file | level 1 (before level 2) | before the first pass | after the first pass | after the second pass |
|---|---|---|---|---|
| MesonCore.v (checker, `meson_sound`) | 169 | 169 | 169 | 169 |
| Meson.v (level 1 search, options) | 211 | 295 | 294 | 301 |
| MesonFO.v (level 2) | 0 | 915 | 847 | 844 |

The checker and its soundness proof were not touched by level 2. The
mechanisms of level 2, each with the general rule it implements, its
source, its size in MesonFO.v (about, with comments) and what it gains on
the bench (392 problems of mathcomp boot; "alone" = only this option on;
from BENCH2.md):

| mechanism | general rule | source | lines | gain |
|---|---|---|---|---|
| clauses with variables, unification, instances collected and checked by level 1 | Herbrand: a refutation uses finitely many ground instances | HOL Light meson.ml; Harrison's Handbook, chapter 3 | ~250 | the base: 63 |
| higher-order spine in Elpi's unification (`unif`) | `?F a1 .. ak` against `g b1 .. bn` gives `?F := g b1 .. b(n-k)` (curried application) | none (first-order unification on curried terms) | 28 | not measured alone |
| Skolemization of the statements and of definitions hiding a `forall` in premises, case split per Skolem term (`meson_skolem_in`, `meson_skolem`, `@id` hole for the leaf goal) | a ∀ in a negative position becomes a Skolem function; Rocq has no choice, so a case split (drinker's paradox, from `classic`) replaces each Skolem term by a variable | Handbook, chapter 3 (Skolemization); case split: none | ~230 | 191 → 214 |
| unfolding of definitions (`Meson Unfold`) | a constant whose body is a formula is read as its body | none (HOL Light rewrites with definitions before) | ~75 (with views) | alone 63 → 98 |
| views (`Meson Views`) | `reflect P b` is read as `P <-> b` | none (mathcomp convention) | (with unfolding) | alone 63 → 77 |
| conversion (`Meson Conversion`) | two atoms match when Rocq's unification makes them convertible, only when one is ground | none | ~40 | alone 63 → 130 |
| cache of slow failures of Rocq's unification | a failure > 5 ms is not tried again in the same search | memoization; HOL Light caches continuations instead | ~60 | time only: 2 timeouts → 0 |
| Skolem clash (`sk-clash`) | a Skolem term against another rigid head is not convertible | none | 23 | time only (7 s per call on fingraph.finv_f_cycle) |
| budget (`Meson Budget`), term size (`Meson Term Size`) | bound the number of steps and the size of an atom | HOL Light's inference limit | ~35 | bounds (eqtype.compareP: 13 s → 1.7 s failure) |
| equality axioms in a second search (`Meson Equality`) | reflexivity, `x = y -> x = z -> y = z`, congruence per symbol and position, as lemmas with proofs | HOL Light meson.ml `create_equality_axioms` | ~110 | 214 → 244 (333: 200 → 205) |

The `@id` at a leaf of the case split is not a workaround: it gives the
hole for the rest of the proof its type `F1 -> .. -> Fn -> G`; a cast
would do the same, but Rocq then showed the types of the proofs instead,
with β-redexes left by unfolding.

Removed in the first pass:
- rigid skeletons (an index of the clauses by the weak head normal forms
  of their atoms, about 65 lines): they were made for the budget cases and
  solved none of them; without them the 392 gives the same 244 problems,
  the 333 loses one (morphism.eq_morphim, 205 → 204: budget exhausted),
  failure time unchanged;
- the mode "on" of `Meson Equality` (axioms from the first search): it
  lost 15 problems on the 392 and 2 on the 333; the option is now a flag,
  on by default (second search with the axioms), `Unset Meson Equality`
  for no equality reasoning;
- bench/configs2eq.txt (configurations of the three modes).

Kept although they could be fewer: the options `Meson Unfold`, `Meson
Views` and `Meson Conversion` are on in the default and turned off only
to measure each mechanism alone (bench/configs2.txt); each costs one
line of Elpi.

Second pass (same day, commits 079d20c and aad3ca1), same problems
solved (BENCH2.md, Second cleaning pass):
- a defect found by reading: with `Meson Equality` set, a failing goal
  where `=` does not occur was searched a second time with exactly the
  same clauses (no equality axiom to add), so its failure took twice the
  time. `solve` now computes the hypotheses once and runs the second
  search only when `=` occurs (`has-eq`, a traversal without
  type-checking); the axioms are built only for the second search
  (building them before the first one, as 079d20c did, raised the median
  time of a solved attempt on the 392 from 0.068 to 0.081 s; fixed in
  aad3ca1). `solve-with` runs one search; it replaces `solve-pass`,
  whose boolean argument is gone. Before:

  ```
  solve (goal _ _ _ _ _ as Goal) GL :-
    if (eq-on) (if (retry-first => solve-pass ff Goal T) true (solve-pass tt Goal T))
               (solve-pass ff Goal T),
  ```

  after:

  ```
  solve (goal Ctx _ G _ Args as Goal) GL :-
    std.map Args lemma Lss, std.flatten Lss Ls, ctx-hyps Ctx Cs, std.append Ls Cs Hs, !,
    if (eq-on, std.unzip Hs _ Ss, has-eq [G|Ss])
       (if (retry-first => solve-with Goal Hs T) true
           (eq-axioms [G|Ss] EAx, solve-with Goal {std.append Hs EAx} T))
       (solve-with Goal Hs T),
  ```
- the readers of the options `Meson Equality` and `Meson Term Size`
  (`eq-on`, `term-size-limit`) moved from MesonFO.v to the database
  `meson.options` of Meson.v, with the other option readers; a stale
  declaration of `eq-on` in `meson.readings` removed;
- dead code: a test `NA >= 0` (always true) in `cong-build`;
- comments: `search` described arguments it no longer has (now its
  actual arguments); the two Skolem lemmas each under their own comment
  (the comment of `meson_skolem` was above `meson_skolem_in`); option
  comments of Meson.v; a lambda replaced by a partial application
  (`std.map GCs (clause-rules goal-clause) GRs`).

Not changed: MesonCore.v; the bench scripts (only a comment of
bench/limited.sh rewrapped); the level-1 Elpi predicates `nat`, `int`
and `list` keep their names (they convert Rocq terms to Elpi values and
back, although the names look like types). The outputs of the equality
runs (bench/_out2m_eq392.{txt,time}, _out2m_eqho.{txt,time}), left
untracked in bench/, moved to bench/_dbg/ with the other run outputs (not
in git).
