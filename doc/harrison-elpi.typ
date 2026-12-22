#set document(title: "Harrison's automated reasoning procedures in Elpi")
#set page(numbering: "1")
#set text(size: 10pt)
#set heading(numbering: "1.1")
#show raw.where(block: true): set block(fill: luma(245), inset: 6pt, radius: 3pt, width: 100%)

#align(center)[
  #text(size: 16pt, weight: "bold")[Harrison's automated reasoning procedures in Elpi]
]

This document describes an Elpi (λProlog) version of the procedures of John
Harrison's _Handbook of Practical Logic and Automated Reasoning_ (Cambridge
University Press, 2009). Harrison's OCaml code
(#link("https://www.cl.cam.ac.uk/~jrh13/atp/"), © 2003–2007 John Harrison,
BSD licence, kept in `LICENSE-Harrison.txt`) is used as the specification of
what each procedure computes, not as a template: the Elpi files are written
with Elpi's own means and do not follow the OCaml line by line.

Each section follows the book's order and gives what the procedure computes,
the OCaml approach in brief, the Elpi version with its key clauses, the tests,
and what is left.

All Elpi code runs with Elpi 3.7.1. Line counts exclude blank lines and
comments. OCaml timings come from Harrison's code compiled with `ocamlopt`
(OCaml 4.14.2) from a preprocessed copy (`tools/build-ocaml.sh`), Elpi timings
from `elpi -test`; both on the same machine, under `nice -n 19`.

= Formulas, parser and printer

*What it computes.* The type of formulas of first-order logic, a parser for
Harrison's concrete syntax (`forall x. P(x) ==> Q(f(x))`) and a printer.

*OCaml.* A polymorphic type with `Forall of string * formula`; variables are
strings, so later procedures need substitution, renaming and fresh-name
generation. The parser is written with combinators over token lists and
exceptions for backtracking.

*Elpi.* Terms are `fn "f" [T1, ..., Tn]`; bound variables are Elpi binders
(higher-order abstract syntax), propositional variables are atoms without
arguments:

```
type all, ex (term -> form) -> form.
type (&&), (||), (-->), (<-->) form -> form -> form.
```

`forall x. P(x)` is `all x\ atom "P" [x]`. Elpi's token families give
the book's precedences for free: `<-->` < `-->` < `||` < `&&`, so formulas can
also be written directly in Elpi, for example `all x\ atom "P" [x] --> atom "Q" [x]`.

- *Binders (pi/HOAS) replace names.* The parser reads `forall x.` by
  introducing a fresh Elpi constant for `x`, so the body is built under the
  binder with no renaming code:
  ```
  quant Q E [X|I] O (Q G) :- pi x\ quant Q [bnd X x|E] I O (G x).
  ```
  Alpha-equivalence is Elpi's term equality; substitution of a term `T` for
  a bound variable is the application `F T`.
- *Backtracking replaces exceptions.* Where the OCaml parser does
  `try ... with Failure _ ->`, the Elpi parser simply has alternative
  clauses (for example an infix atom `(x + y) < z` is tried before a
  parenthesised formula).
- *Local hypotheses (`=>`) name bound variables when printing*: under each
  binder the printer assumes `name-of x "x1"` and prints with it.

Free variables of a source text are kept as `fvar "x"`; procedures that need
them as unknowns turn them into Elpi unification variables.

= Propositional logic

*What it computes.* Evaluation of a formula in a valuation, truth-table
tautology checking, simplification, negation normal form, and disjunctive
and conjunctive normal forms as sets of sets of literals (`prop.ml`).

*OCaml.* Valuations are functions from atoms to booleans; `onallvaluations`
enumerates them by explicit recursion; DNF is computed by distributing sets
of sets with `allpairs union`.

*Elpi.*

- *Local hypotheses (`=>`) replace valuation functions.* A valuation is the
  set of hypotheses `true-atom A` in force; every other atom is false:
  ```
  eval (atom R As) :- true-atom (atom R As), !.
  falsifiable [] F :- not (eval F).
  falsifiable [A|As] F :- true-atom A => falsifiable As F.
  falsifiable [_|As] F :- falsifiable As F.
  tautology F :- not (falsifiable {atoms F} F).
  ```
- *Search replaces enumeration.* `falsifiable` enumerates valuations by
  backtracking and stops at the first counter-model. The truth-table DNF
  collects all solutions of `satisfying` with `findall`.
- *Relations replace set-of-sets algebra.* A disjunct of the DNF is a choice
  of one side of each disjunction, a clause of the CNF a choice of one side of
  each conjunction; the normal forms are the sets of all solutions:
  ```
  disjunct (P && Q) D :- !, disjunct P D1, disjunct Q D2, union D1 D2 D.
  disjunct (P || Q) D :- !, (disjunct P D ; disjunct Q D).
  disjunct L [L].
  ```
  The same idea gives the atoms of a formula (`atom-of`, all solutions of a
  relation walking the immediate subformulas `sub`).
- Simplification and negation normal form are plain rewriting by clauses with
  cuts, as in OCaml.

Sets are sorted lists without duplicates, ordered by Elpi's `cmp_term`
(`lib.elpi`); membership uses `==` so that it never instantiates variables.

*Tests* (`tests/prop-examples.elpi`). All the examples of `prop.ml`: 19
tautologies and non-tautologies, evaluation, substitution, duality,
simplification, NNF, raw DNF, DNF by truth tables, DNF and CNF as sets. The
expected values are those printed by the OCaml code; formulas are compared
up to alpha-equivalence and sets of clauses as sets. All pass.

= Generated propositional problems

*What it computes.* Formulas stating Ramsey bounds, equivalence of ripple-carry
and carry-select adders, and primality of a number through a multiplier
circuit (`propexamples.ml`), used as larger tautology tests.

*Elpi.* A bit vector is an Elpi function `int -> form` (a `func` relation);
OCaml closures such as `fun i -> if i = 0 then False else c i` become
lambda-abstractions `i\ f\ if (i = 0) (f = bot) (C i f)`. The `k`-element
subsets used by `ramsey` are all the solutions of a relation `choose`.
The generated formulas are identical to the OCaml ones (checked on
`ramsey 3 3 4`, `ripplecarry 2` and `prime 7`).

*Tests* (`tests/propexamples-examples.elpi`): see the timing table in the
last section.

= Definitional CNF

*What it computes.* A CNF equisatisfiable with a formula, linear in its size,
obtained by naming subformulas with new atoms (`defcnf.ml`); `defcnfs` keeps
the top conjunctions and disjunctions unnamed.

*OCaml.* New atoms are `p_1`, `p_2`, … from a counter, started above the
largest index already used; definitions are kept in a finite map from
formulas to atoms, threaded through the recursion with the counter.

*Elpi.*

- *Fresh constants (`pi`) replace the counter.* A new atom is an Elpi
  constant `v` of type `form`, so no clash with existing atoms is possible
  and no index has to be computed.
- *The program is the finite map.* Each definition is a local hypothesis
  `defined F v`, indexed on `F` by a discrimination tree
  (`:index (4) "DTree"`); a later identical subformula finds it by a query
  instead of a map lookup. The definitional clauses are not threaded through
  the recursion either: at the end they are all the solutions of a query on
  the definitions in scope.
  ```
  define F K :- defined F V, !, K V.
  define F K :- pi v\ defined F v => K v.
  definition Cls :- defined F V, simpcnf (V <--> F) Cls.
  mk_defcnf Def F K :- Def {nenf F} (g\ K {unions [{simpcnf g} | {solutions definition}]}).
  ```
- *Continuations.* The new constants exist only inside the scope of their
  `pi`, so the result cannot be returned: the procedures pass the literal
  standing for a formula to a continuation `K`, and `defcnf F K` gives the
  clauses to `K` (`defcnfs F dpll` runs DPLL on the definitional CNF of `F`).

*Before the cleaning* the list of definition clauses was an extra argument
of every predicate and of every continuation (`K V Ds`); it is now read off
the hypotheses. 25 → 27 lines.

*Tests.* The book's example gives 10 clauses with `defcnf` and 5 with
`defcnfs`, as in OCaml (the clauses themselves differ only by the names of
the new atoms); equisatisfiability is checked on three formulas.

*Left.* `defcnf3` (3-CNF variant) is not translated.

= Davis–Putnam and DPLL

*What it computes.* Satisfiability of a set of clauses by the Davis–Putnam
procedure (one-literal rule, pure-literal rule, resolution elimination of an
atom) and by DPLL (one-literal rule and case splits) (`dp.ml`).

*OCaml.* The clause set is transformed and copied at each step; rules signal
that they do not apply by raising exceptions caught with `try ... with`.
`dpli` makes the DPLL backtracking explicit with a trail of guessed and
deduced literals, `dplb` adds backjumping and clause learning.

*Elpi.* The clause set is not a data structure that the rules rewrite: it
lives in the program, and the rules only add hypotheses.

- *Clauses are program facts, occurrences are found by indexing.* A clause
  `C` (its sorted literals) is a hypothesis `clause C`, with one hypothesis
  `in-clause L C` for each of its literals. `in-clause` is indexed on the
  literal by a discrimination tree (`:index (3) "DTree"`, deep enough to see
  the atom's name under a `neg`), so "the clauses containing `L`" is a query,
  not a scan of the clause list.
- *Hypotheses hide instead of rewriting.* Making `L` true adds two
  hypotheses: `removes L` (the clauses containing `L` are gone) and
  `deletes NL` (the negation of `L` is gone from its clauses). The
  pure-literal rule adds `removes L`, eliminating the atom `P` by resolution
  adds `removes P` and `removes (neg P)` plus the new clauses. A clause is
  seen through these hypotheses (`remaining`, `short`); nothing is copied
  and backtracking undoes everything.
  ```
  holds L G :- negate L NL, (removes L, deletes NL) => G.
  ```
- *One procedure, two strategies.* The one-literal and pure-literal rules
  are shared; the last rule is resolution for Davis–Putnam and a case split
  for DPLL. Atoms are scored from an occurrence table, as in `dp.ml`
  (Davis–Putnam: least `m n - m - n`, DPLL: most occurrences `m + n`):
  ```
  sat S :- clause C, short C R, !, R = [U], holds U (sat S).
  sat S :- std.findall (occurrences P_ M_ N_) Os, next S Os.
  next S Os :- std.map-filter Os pure [H|Hs], !, [H|Hs] => sat S.
  next S [O|Os] :- !, std.fold Os O (better S) (occurrences P _ _), apply S P.
  next _ [].
  apply splitting P :- holds P (sat splitting) ; holds (neg P) (sat splitting).
  ```
  A clause with nothing left makes `R = [U]` fail, which is the
  empty-clause rule. The case split is a disjunction: the backtracking
  that `dpli` makes explicit with its trail is Elpi's own, so `dpli` needs no
  separate version.
- *Resolvents by hypotheses.* To eliminate `P`, the clauses containing
  `neg P` become hypotheses `partner D`; while a clause containing `P` is
  chosen, the negations of its other literals are hypotheses `clashes`, so a
  tautological resolvent is rejected by indexed lookups before any union is
  built:
  ```
  resolvent P R :- in-current P C, std.filter C (l\ not (l = P)) C1,
    std.map C1 (l\ h\ sigma N\ negate l N, h = clashes N) Hs,
    Hs => (partner D, clash-free D, union C1 D R).
  ```
  A resolvent already in the set is detected by one lookup of `clause R`
  (discrimination tree on the whole literal list).
- The internal predicates are in `namespace dp`, as names like `count` or
  `resolvent` are also used by the first-order chapters.

*Before the cleaning* (49 lines) Davis–Putnam rebuilt the clause list at
each step with the sorted-list set operations of `lib.elpi` (`union`,
`subtract`, `setify` and `mem` interpreted over `cmp_term`), and found pure
literals and occurrence counts by scanning all clauses for each literal.
Its resolvents were collected by `solutions (resolvent P P' Cls)`: Elpi's
`findall` copies its whole goal for every solution, so every resolvent
copied the entire clause set; this alone made the old version quadratic.
DPLL scanned the clause list at each node, split on the first open literal
and had no pure-literal rule. Now (87 lines) both follow `dp.ml`'s rules
and heuristics; the extra lines are the pure-literal rule and the
occurrence table that the old DPLL skipped, the index declarations and the
hypothesis machinery. One difference with `dp.ml` remains: when the
one-literal rule shortens two clauses to the same literals, they stay two
facts (`dp.ml`'s `setify` would merge them); this only changes the counts
used to choose the next atom.

*Tests* (`tests/dp-examples.elpi`): 12 examples, all pass.

*Left.* `dplb` (backjumping and learning) is not translated: Elpi's
backtracking is chronological, and a non-chronological version would need the
explicit trail again.

= First-order terms and substitution

*What it computes.* Free variables, substitution, universal closure and the
function symbols of a formula (`fol.ml`).

*OCaml.* Finite maps from variable names to terms, a `variant` function to
rename bound variables away from free ones, and the computation of free
variables at every step.

*Elpi.*

- *HOAS replaces substitution and renaming.* Instantiating `all F` with a
  term `T` is the application `F T`; capture cannot happen, so `variant`
  and the free-variable checks of the OCaml substitution have no counterpart.
- *Local hypotheses (`=>`) give the remaining substitutions.* A generic
  `copy` relation rebuilds a term; replacing the free variable `x` by `T` is
  `copy` under the hypothesis `copy (fvar "x") T`, the usual λProlog idiom:
  ```
  bind-fvar N X F G :- (copy (fvar N) X :- !) => copyf F G.
  ```
  The universal closure (`generalize`) binds each free variable with a `pi`
  and abstracts it: `(pi x\ bind-fvar n x f (B x)), g = all B`.
- *Unification variables replace explicit variables.* `unknowns` turns the
  free variables of a formula into Elpi unification variables; the provers
  below then never manipulate substitutions.
- *Relations collect.* Free variables and function symbols are all the
  solutions of relations walking the formula (`on-args`), with `pi` to go
  under binders.

*Left.* The semantics of first-order formulas in finite interpretations
(`holds`) is not translated.

= Prenex form and Skolemisation

*What it computes.* Simplification with quantifiers, negation normal form,
prenex normal form and Skolem normal form (`skolem.ml`).

*OCaml.* Quantifier clauses added to separate copies of `psimplify` and
`nnf`; `pullquants` renames bound variables with `variant` to avoid capture;
Skolem functions get names `f_y`, `c_y` made distinct from existing symbols.

*Elpi.*

- *Extensible predicates replace copies.* The quantifier clauses are
  added to the propositional `psimplify`, `psimplify1` and `nnf.raw` of
  `prop.elpi` with `:before "...default"`, instead of writing new versions.
- *Higher-order patterns detect vacuous quantifiers.* The head
  `psimplify1 (all (x\ P)) P` only matches when `x` does not occur in the
  body, which replaces the free-variable test.
- *Moving binders replaces renaming.* Pulling a quantifier out shares or
  moves the Elpi binder, so no variable is ever renamed:
  ```
  pullquants (all P && all Q) (all R) :- !, pi x\ pullquants (P x && Q x) (R x).
  ```
- *Fresh constants (`pi`) replace fresh names.* Skolem functions are Elpi
  constants introduced by `pi` (as many as there are existentials), so they
  cannot clash with the symbols of the formula. Since they only exist inside
  their `pi`, `askolemize` and `skolemize` pass the result to a
  continuation; all the provers below run inside it. The arguments of a
  Skolem function are the universal variables in scope that occur in the
  existential body (builtin `occurs`).
- `skolemize` keeps the universal prefix (`forall x1 ... xn. M`) instead of
  removing it: the provers instantiate it by application.

*Tests* (`tests/skolem-examples.elpi`): the five examples of `skolem.ml`
pass; formulas are compared up to alpha-equivalence, Skolemised formulas up
to the names of Skolem functions and free variables (by unification with the
OCaml result in which these names become unknowns).

= Timings and line counts

Times in seconds; OCaml with Harrison's code compiled by `ocamlopt`.

#table(
  columns: 3,
  [*Example*], [*OCaml*], [*Elpi*],
  [`tautology (prime 7)`], [0.003], [0.04],
  [`tautology (ramsey 3 3 6)`], [0.39], [1.27],
  [`dptaut (prime 11)`], [0.055], [5.7],
  [`dplltaut (prime 11)`], [0.015], [0.24],
  [`dplltaut (prime 9)` (false)], [0.015], [0.17],
  [`dplltaut (prime 13)`], [0.015], [0.20],
  [`dplltaut (prime 17)`], [0.12], [2.0],
  [`dptaut (ramsey 3 3 6)`], [0.31], [27.1],
  [`dplltaut (ramsey 3 3 6)`], [0.012], [0.05],
)

The Davis–Putnam procedure is about 100 times slower in Elpi: it spends its
time in set operations on clause lists (sorting with `cmp_term`, membership),
which are built-in and compiled in OCaml. DPLL, which works by assumptions
instead of rebuilding clause sets, is 4 to 16 times slower.

Lines without blank lines and comments (OCaml without its example sections):

#table(
  columns: 4,
  [*File*], [*OCaml*], [*Elpi*], [*Examples passing*],
  [`formulas.ml` + parser/printer of `fol.ml`, `intro.ml`], [≈ 205], [162 (+32 `lib.elpi`)], [—],
  [`prop.ml`], [152], [153], [19/19],
  [`propexamples.ml`], [73], [81], [6/6],
  [`defcnf.ml`], [46], [25], [defcnf part of `dp`],
  [`dp.ml`], [103 (with `dpli`, `dplb`)], [49], [12/12],
  [`fol.ml`], [164 (with parser, printer, semantics)], [45], [—],
  [`skolem.ml`], [87], [54], [5/5],
)
