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

= Summary

#table(
  columns: 5,
  [*Procedure*], [*OCaml lines*], [*Elpi lines*], [*Examples*], [*Status*],
  [formulas, parser, printer], [], [], [], [done],
  [prop], [], [], [19/19], [done],
)
