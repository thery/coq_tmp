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
  two atoms are the same when they are syntactically equal.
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
case. `meson_split` is `meson_split 2`: our choice, the best total time
on Pelletier and Metis with small proof terms (table `meson_split` of
[BENCH.md](BENCH.md#meson_split)); HOL Light's `meson_split_limit` is 8.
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
