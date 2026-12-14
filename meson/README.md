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

Build with `make` (it uses `rocq makefile` and `_RocqProject`).

## Benchmark

`sh bench/run.sh` (from this directory) rebuilds, runs `tauto`,
`intuition`, `firstorder` and `meson` on Pelletier's propositional
problems 1-17 and on 11 goals with mathcomp atoms (`bench/Problems.v`),
3 times (`RUNS=1` for one run) and prints tables of medians: time of
each attempt, time of `Qed` and size of the proof term of each solved
problem (`bench/TermSize.v`), and for `meson` the number of clauses and
the size of the certificate. The last measured tables are in
[BENCH.md](BENCH.md). `bench/MesonProofs.v`, built by `make`, proves all
the problems with `meson`. On p12 the definitional clausal form makes
`meson` slower than the clausal form by distribution of the first
version (about 10.7 s against 2.5 s, see BENCH.md).

## Design

**Trusted part** ([MesonCore.v](MesonCore.v)). A formula `form` has atoms
`FAtom i`, where `i` is an index in an environment `env : seq Prop`, and
the constructors `FTop`, `FBot`, `FAnd`, `FOr`, `FImp`; `~ A` and `A <-> B`
are reified as `A -> False` and `(A -> B) /\ (B -> A)`, which are their
definitions in Rocq. `fsem env f : Prop` is its meaning. A literal is a
sign and a formula: its atom is a subformula of the goal and means what
this subformula means, so the new atoms of a definitional clausal form
need no new environment. `clauses f` is the definitional clausal form of
`~ f`: read with a polarity, a formula is a conjunction of `parts`
(conjunctions are split, as `andcnf` in J. Harrison, *Handbook of
Practical Logic and Automated Reasoning*, section 2.9) and each part a
disjunction of `lits` (disjunctions are flattened, as `orcnf`); a literal
that is itself a conjunction is a new atom, defined by one implication
only, the one its polarity needs (D. A. Plaisted and S. Greenbaum, "A
structure-preserving clause form translation", J. Symbolic Computation
2(3), 1986), and its definition is split and flattened the same way. There
is no distribution, so the number of clauses is linear in the size of the
goal. The checker `mcheck` takes `clauses f` and a certificate.
The only theorem used by the tactic is

```
Theorem meson_sound env f k ts : mcheck f k ts = true -> fsem env f.
```

**Certificate.** A connection tableau, that is a model elimination proof
written as a tree: `k` is the start clause, and each of its literals is
refuted by a `cert`: `Red` (reduction: the complementary literal is on the
path from the root) or `Ext k' ts` (extension with clause `k'`: the other
literals of `k'` are refuted by `ts`, with the current literal added to
the path). This is the proof object MESON builds anyway, so the search
only has to record its steps, and the checker is a direct structural
recursion. A resolution refutation would need a separate translation
from the tableau.

**Soundness proof.** Assume `~ fsem env f` (case analysis with `classic`).
Then the clauses of the parts of `~ f` hold (`parts_sound`,
`lits_sound`), and so do the definitions whatever `f` (`def_sound`,
`defs_sound`): an atom means its subformula, so its definition is a
tautology (proved with `classic`). A tableau node for a literal that
holds, under a path of literals that hold, gives `False` (`check_sound`,
by mutual induction on certificates). The start clause holds, so one of
its literals holds, hence `False`.

**Untrusted part** ([Meson.v](Meson.v), in Elpi). Reification of the goal
and the hypotheses into a formula and a list of atoms; the clauses are
computed by evaluating `clauses f` with `vm_compute`, so the search
works on exactly the clauses the checker uses. Tautologies, repeated and
subsumed clauses are left out of the search (as `simpcnf` does in
Harrison's book); they stay in the clause list, the certificate just does
not use them. The search is model elimination as in J. Harrison,
*Handbook of Practical Logic and Automated Reasoning*, section 3.15
(`mexpand`, `mexpands`, `puremeson`), and HOL Light's `meson.ml`: clauses
are used as contrapositive rules, the search starts from the clauses with
negative literals only, reduction is tried before extension, a literal
already on the path is not refuted again, the bound is the number of
subgoals and is split between the two halves of a list of subgoals
(Harrison's divide and conquer), and iterative deepening goes up to 100.
The tactic then applies `meson_sound` and closes `mcheck f k ts = true` by
`vm_compute; reflexivity`; the kernel checks it again at `Qed` (VM cast).
