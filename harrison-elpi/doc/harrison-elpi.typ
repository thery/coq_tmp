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
from `elpi -test`; both on the same machine, under `nice -n 19`. The
last section compares CPU times measured by `tools/bench.sh`.

= The introductory example: algebraic expressions

*What it computes* (`intro.ml`, chapter 1). Expressions built from
variables, integer constants, `+` and `*`; a simplifier applying
$0 + x = x$, $1 · x = x$, $0 · x = 0$ and the arithmetic of constants,
bottom-up; a lexer, a recursive-descent parser (`+` and `*` right
associative, `*` binding tighter) and two printers: one bracketing every
sum and product, one bracketing only where the precedences require it.

*Elpi* (`intro.elpi`). The type is `data expression` with the
constructors `evar`, `const`, `add`, `mul` (`var` is an Elpi built-in).
`simplify1` is Harrison's `match` as clauses tried in the same order, each
ending with a cut; `simplify` simplifies the operands first. The parser
functions return the expression and the remaining tokens, as in OCaml;
Harrison's `failwith` becomes `halt` with the same message. The lexer of
`intro.ml` (`explode`, `lex`) is the one in `formulas.elpi`, which every
parser uses. Harrison's two printers are both called `string_of_exp` (the
second shadows the first); in Elpi they are `string-of-exp1` and
`string-of-exp`, and `print-exp` prints `<<e>>`, as the printer
Harrison installs in the toplevel.

*Tests* (`tests/intro-examples.elpi`, 22): the book's examples in order
(the expression value, `simplify`, the two `lex` examples, the parser on
`x + 1` and on the long expression, both printers on the book's
expressions) and nine extra `simplify` examples, one or more per rule;
results compared with Harrison's OCaml (`tools/ocaml-intro.sh`, which runs
`tools/ocaml/intro.ml` with the code of `intro.ml` in front, since later
files reuse its names).

*Left.* Nothing. The three error messages of the parser are not tested
(`halt` stops the run).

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

- *Unification variables replace valuation functions.* A formula is
  translated once into an Elpi goal with one unification variable per atom:
  `p /\ ~q` becomes `(P = tt, not (Q = tt))`, the connectives being Elpi's
  conjunction, disjunction and negation. A valuation is a binding of the
  variables, evaluating the formula is running the goal, and trying all
  valuations is backtracking over the bindings:
  ```
  eval-goal (atom R As) (V = tt) :- atom-var (atom R As) V, !.
  eval-goal (P && Q) (G, H) :- eval-goal P G, eval-goal Q H.
  falsifiable [] G :- not G.
  falsifiable [V|Vs] G :- V = tt, falsifiable Vs G.
  falsifiable [V|Vs] G :- V = ff, falsifiable Vs G.
  tautology F :- valuation-goal {atoms F} F Vs G, not (falsifiable Vs G).
  ```
- *Search replaces enumeration.* `falsifiable` enumerates valuations by
  backtracking and stops at the first counter-model. The truth-table DNF
  collects all solutions of `satisfying` with `findall`.
- *Sets of sets by accumulation.* Up to the fourth pass a disjunct of the
  DNF was a solution of a relation choosing one side of each disjunction
  (`disjunct (P || Q) D :- disjunct P D ; disjunct Q D`), the DNF the set
  of all solutions; the fifth pass computes the list directly, as
  Harrison's `allpairs union`, since collecting the solutions with
  `findall` cost 40 % more (one CNF of `resolution p34`: 205 → 133 µs):
  ```
  dnf-sets (P && Q) Acc R :- !, allpairs-union {dnf-sets P []} {dnf-sets Q []} Acc R.
  dnf-sets (P || Q) Acc R :- !, dnf-sets P {dnf-sets Q Acc} R.
  dnf-sets L Acc [[L]|Acc].
  ```
  The relational idea gives the atoms of a formula (`atom-of`, all solutions of a
  relation walking the immediate subformulas `sub`).
- Simplification and negation normal form are plain rewriting by clauses with
  cuts, as in OCaml.

*Third pass.* The second pass kept a valuation as hypotheses `true-atom A`
and evaluated with a predicate `eval` walking the formula: at each of the
2#super[k] valuations, a clause selection per connective and a search of
the hypotheses per atom (`tautology (prime 7)`: 129 418 Elpi goals, 40 137
of them `eval`). The goal is now built once and only run per valuation.
CPU time of the procedure (`tools/bench.sh`, median of 3): `tautology
(prime 7)` 0.036 → 0.011 s, `tautology (ramsey 3 3 6)` 1.22 → 0.28 s, now
as fast as OCaml (0.31 to 0.39 s), whose valuation is a chain of closures looked
up atom by atom. `eval` takes the list of the true atoms. 173 → 185 lines.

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
  definition Cls :- defined F V, definition-cnf V F Cls.
  mk_defcnf Def F K :- Def {nenf F} (g\ K {unions [{simpcnf g} | {solutions definition}]}).
  ```
- *The clauses of a definition are written directly.* A defined formula is
  an operation on two literals, so the clauses of `v <=> p /\ q` are
  `~v \/ p`, `~v \/ q` and `v \/ ~p \/ ~q` (and likewise for `\/` and
  `<=>`); they are sorted as sets, and filtered (tautologies, subsumed
  clauses) as `simpcnf` does only when `p` and `q` are on the same atom:
  otherwise there is nothing to filter. `dp.ml` runs the general `simpcnf` on each definition (NNF,
  distribution, sorting, subsumption); the tests check, for each operation
  and each pair of literals among `p`, `~p`, `q`, `~q`, that both give the
  same clauses.
- *Continuations.* The new constants exist only inside the scope of their
  `pi`, so the result cannot be returned: the procedures pass the literal
  standing for a formula to a continuation `K`, and `defcnf F K` gives the
  clauses to `K` (`defcnfs F dpll` runs DPLL on the definitional CNF of `F`).
  The continuations are partial applications of named predicates, not
  lambdas (see "Where the time goes" below):
  ```
  defstep Op P Q K :- maincnf P (defstep.right Op Q K).
  defstep.right Op Q K P :- maincnf Q (define-op Op P K).
  define-op Op P K Q :- define (Op P Q) K.
  ```

*Before the cleaning* the list of definition clauses was an extra argument
of every predicate and of every continuation (`K V Ds`); it is now read off
the hypotheses. 25 → 37 lines (the named continuations take 10).

*Second pass* (37 → 46 lines). The general `simpcnf` on each definition
took 0.3 ms for `v <=> p /\ q` and 1.5 ms for `v <=> (p <=> q)`: the 51
definitions of `prime 11` cost more than OCaml's whole `dplltaut (prime 11)`.
With the direct clauses, the definitional CNF of `prime 11` takes about a
third of its former time.

*Third pass.* The filtering of the clauses of each definition (a search for
tautologies and for subsumed clauses among three or four clauses) took
15 ms of the 60 ms of `dplltaut (prime 11)`; it is now only done when the
two literals are on the same atom. CPU time of the procedure, best of 5
alternated runs: 0.059 → 0.035 s (OCaml 0.012 s). 46 → 47 lines.

*Tests.* The book's example gives 10 clauses with `defcnf` and 5 with
`defcnfs`, as in OCaml (the clauses themselves differ only by the names of
the new atoms); equisatisfiability is checked on three formulas, and the
direct clauses of a definition against `simpcnf` (48 cases).

*Left.* `defcnf3` (3-CNF variant) is not translated.

= Davis–Putnam and DPLL

*What it computes.* Satisfiability of a set of clauses by the Davis–Putnam
procedure (one-literal rule, pure-literal rule, resolution elimination of an
atom) and by DPLL (one-literal rule and case splits) (`dp.ml`).

*OCaml.* The clause set is transformed and copied at each step; rules signal
that they do not apply by raising exceptions caught with `try ... with`.
The occurrence counts that choose the next atom are computed from the whole
clause list at each step. `dpli` makes the DPLL backtracking explicit with
a trail of guessed and deduced literals, `dplb` adds backjumping and clause
learning.

*Elpi.* The clause set is not a data structure that the rules rewrite: it
lives in the program, and the rules only add hypotheses.

- *Literals are numbers.* When clauses are added, each atom gets a code
  (2, 4, 6, … in the order met) and its negation the next odd number; a
  clause is the sorted list of its codes. The atoms are looked up once, in a
  discrimination tree on formulas; afterwards every lookup is on an integer
  (first-argument indexing). The opposite of a literal is a fact given with
  the code, so the hot loops do no arithmetic for it.
- *Clauses are program facts, occurrences are found by indexing.* A clause
  `C` is a hypothesis `clause C`, and for each literal `L` a hypothesis
  `with L Cs` lists the clauses containing `L`, the last added first (sixth
  pass: a new clause shadows the previous list of each of its literals, so
  "the clauses containing `L`" is one indexed query, not a `findall` over
  one hypothesis per clause and literal). Clauses are added once, with `add-clauses`; a
  caller that grows the set, as the first-order Davis–Putnam loop does, adds
  only the new clauses.
- *Hypotheses hide instead of rewriting.* Making `L` true adds two
  hypotheses: `status L removed` (the clauses containing `L` are gone) and
  `status NL deleted` (the negation of `L` is gone from its clauses). The
  pure-literal rule adds `status L removed`, eliminating the atom `P` by
  resolution marks both its literals removed and adds the new clauses. A
  clause is seen through these hypotheses (`remaining`, `short`), one
  indexed query per literal; nothing is copied and backtracking undoes
  everything. (The second pass had two predicates, `removes` and
  `deletes`, so a literal of neither kind cost two failing queries; with
  one, `davisputnam p29` takes 3.1 s instead of 3.55 s.)
- *The one-literal rule propagates from the literal just falsified.* Only
  the clauses containing `NL` can become unit when `L` is made true, so
  `assume` looks at those (one indexed query) instead of scanning the set.
  A clause with nothing left makes `R = [U]` fail, which is the
  empty-clause rule.
- *An occurrence table passed along the search.* The number of current
  clauses containing each literal is kept in a map from codes to counts
  (Elpi's `std.int.map`), passed to the continuations. A rule changes it for
  the clauses it touches: making `L` true takes out the clauses of `L`, and
  the entry of `NL`; a resolvent adds its literals. The table is scanned at
  each step, in the order of the codes, for pure literals (a code without
  its opposite) and for the best atom, scored as in `dp.ml` (Davis–Putnam:
  least `m n - m - n`, DPLL: most occurrences `m + n`):
  ```
  assume L K T :- opposite L NL, remove-clauses L T T1, std.int.map.remove NL T1 T2,
    (status L removed, status NL deleted) => units {with-list NL} K T2.
  sat S T :- choose S {std.int.map.bindings T} none C, sat.next S C T.
  apply splitting P T :- assume P (sat splitting) T ; assume {opposite P} (sat splitting) T.
  ```
  The case split is a disjunction: the backtracking that `dpli` makes
  explicit with its trail is Elpi's own, so `dpli` needs no separate
  version.
- *Resolvents by merging.* With literals ordered by code, a literal and its
  negation are next to each other, so the union of two sorted clauses
  detects a tautology while merging them.
- The internal predicates are in `namespace dp`, as names like `clause` or
  `resolvent` are also used by the first-order chapters.

*First cleaning* (49 → 92 lines). Davis–Putnam rebuilt the clause list at
each step with the sorted-list set operations of `lib.elpi`, and found pure
literals and occurrence counts by scanning all clauses for each literal.
Its resolvents were collected by `solutions (resolvent P P' Cls)`: Elpi's
`findall` copies its whole goal for every solution, so every resolvent
copied the entire clause set; this alone made the old version quadratic.
DPLL scanned the clause list at each node, split on the first open literal
and had no pure-literal rule. The first cleaning kept formulas as literals
and computed the occurrence table at each step, by counting for every atom
the current clauses containing it.

*Second pass* (92 → 137 lines, mostly the coding of the literals and the table operations). That count was 43 % of the time of
`davisputnam p29`: each count walked every clause containing the literal,
removed or not. The table is now kept up to date by the rules, and the
literals are codes so that it can be an integer map (its values must be
closed terms, which the atoms of the definitional CNF, Elpi constants, are
not). The pure-literal rule now also covers the atoms that occur only
negatively, as `dp.ml`'s `affirmative_negative_rule` does. One difference
with `dp.ml` remains: when the one-literal rule shortens two clauses to the
same literals, they stay two facts (`dp.ml`'s `setify` would merge them);
this only changes the counts used to choose the next atom.

The gain depends on the problem (timings below): keeping the table costs a
few map operations for each literal of each removed clause, about 2 to 5 µs
each in Elpi 3.7.1 (one `std.int.map.add`, `find` or `is` is a builtin
call), while counting at each step costs a walk over the clauses of every
atom. Problems with many steps and little unit propagation gain
(`dptaut (prime 11)`, `dplltaut (ramsey 3 3 6)`, `davisputnam p29`); those
where most of the work is unit propagation lose (`davisputnam p36`).

*Tests* (`tests/dp-examples.elpi`): 13 examples, all pass.

*Left.* `dplb` (backjumping and learning) is not translated: Elpi's
backtracking is chronological, and a non-chronological version would need the
explicit trail again.

= Stålmarck's method

*What it computes.* Tautology checking by Stålmarck's dilemma method
(`stal.ml`): the formula is turned into triplets (definitional CNF), the
triggers of each connective propagate equivalences between literals, and
the dilemma rule splits on a variable at increasing depth (`stalmarck`
prints the level reached, as OCaml does).

*OCaml.* Equivalence classes of literals in a union-find over finite
partial functions; the trigger table of each connective computed once at
module load; a branch is a copy of the union-find; the dilemma intersects
the two branches' equivalences.

*Elpi.*

- *Union-find in unification variables.* Each atom has a cell, an Elpi
  unification variable: unbound, the atom is a root; bound to `link S B`,
  it points to the literal `B` with sign `S`. Union by rank (a hypothesis
  `rank A K`). Merging two classes binds a cell; a contradiction
  (`p` equal to `¬p`) makes `equate` fail, so a contradictory branch is
  simply a failing goal.
- *Triggers as delayed goals.* Each triplet watches the cells of its
  roots with `declare_constraint`: when one is bound (a merge), the
  triplet's triggers are tried again. Saturation is this propagation, with
  no work list.
- *Branches by backtracking.* A dilemma branch is the goal run after one
  more equation; its result (the equivalences, as atom numbers) is saved
  with Elpi's `safe` (`new_safe`, `stash_in_safe`), which survives
  backtracking, and the bindings are undone by failing. `findall` cannot
  be used: it copies its goal but does not undo the bindings of the
  unification variables reached through hypotheses. The intersection of
  the two branches is keyed in a `std.int.map`.
- The triggers are computed as Harrison's (`triggers`, `consequences`,
  `irredundant`; same output on his four examples).

*Tests* (`tests/stal-examples.elpi`, 19): the triggers of the four
connectives (as OCaml), and the level of 15 formulas, from `p ∨ ¬p` to
`mk_adder_test 6 3`, `ramsey 3 3 6` and `prime 11`: the same as OCaml on
all of them.

*Left.* Nothing. Elpi is 6 to 20 times slower (see the timings).

= Binary decision diagrams

*What it computes.* Tautology checking with reduced ordered BDDs
(`bdd.ml`): `bddtaut`, and `ebddtaut`, which builds separate BDDs for the
definitions of the definitional CNF.

*OCaml.* Nodes are integers; a hash-consing table (unique table) from
`(variable, left, right)` to nodes, and a computed table for `and`, in
Harrison's finite partial functions.

*Elpi.*

- *Hash-consing in a map.* The state `bdd U E N C` holds the unique
  table `U` as a `std.string.map` keyed by the decimal forms of the
  variable and the two children (nodes signed for negation), the expansion
  table `E` (a `std.int.map`, node → triple), the next node `N` and the
  computed table `C` (keyed by the two nodes in the same way). The keys
  were first one integer, `(V·B + L)·2B + R + B` with `B = 2^20`: it wraps
  around with the 31- and 32-bit integers of Elpi in the browser, where all
  13 examples gave wrong answers; the strings are right for any width
  at a cost natively: median of 5 runs on one core, `bddtaut (mk_adder_test
  4 2)` 4.22 s with integer keys, 5.31 s with strings; `ebddtaut (prime
  101)` 1.67 s and 2.00 s; `ebddtaut (mk_adder_test 9 5)` 3.32 s and
  4.38 s (OCaml: 0.43 s, 0.14 s, 0.44 s). Elpi has no mutable hash table;
  the builtin map (an OCaml `Map` inside Elpi, closed values only) is the
  nearest.
- *Cost of the tables.* On `mk_adder_test 4 2` the computed table gets
  60 523 entries; a lookup costs about 2.3 µs; removing two of the lookups
  per conjunction saves about 0.2 of 4.2 s, so the map operations take
  about 20 % of the time, the rest is the Elpi goals around them.
- Variables are numbered by hypotheses (`var-number`), in the sorted order
  of the atoms as in OCaml; `bdd-and` makes its calls in the same order,
  so the node counts are identical.

*Tests* (`tests/bdd-examples.elpi`, 13): `bddtaut` and `ebddtaut` on
`prime`, `mk_adder_test` and `ramsey` formulas; answers and number of
nodes identical to OCaml on all (4 873 for `mk_adder_test 4 2`, 9 979 for
`ebddtaut (prime 101)`, 19 845 for `ebddtaut (mk_adder_test 9 5)`).

*Left.* Nothing. Elpi is about 10 times slower.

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

= Herbrand methods

*What it computes.* Gilmore's procedure and the first-order Davis–Putnam
procedure: ground instances of the Skolemised negation over the Herbrand
universe, enumerated by size, until they are propositionally unsatisfiable
(`herbrand.ml`).

*OCaml.* Ground instances are built by substituting tuples of ground terms
for the free variables (finite maps); the Herbrand universe is enumerated by
`groundterms`/`groundtuples`, the loop is a function with eight parameters.

*Elpi.*

- *Closures replace substitution.* The DNF (Gilmore) or CNF (Davis–Putnam)
  of the matrix is computed once under the binders of the universal prefix,
  which gives an Elpi closure `bind (x\ ... body R)`; a ground instance is
  the application of this closure to a tuple of terms:
  ```
  under (all F) P (bind C) :- !, pi x\ under (F x) P (C x).
  under M P (body R) :- P M R.
  instance (bind C) [T|Ts] R :- instance (C T) Ts R.
  ```
- *Relations replace enumeration functions.* Ground terms and tuples of a
  given size are the solutions of two mutually recursive relations
  (`ground-term`, `ground-tuple`).
- *The ground clause set grows in the program.* The loop gives each new
  state to a continuation. For Davis–Putnam, the clauses of a new instance are
  added with `dp.add-clauses` and the rest of the loop runs in their scope, so
  DPLL never reloads the set; Gilmore joins the DNF of an instance with the
  current DNF by `consistent-union` (see Davis–Putnam):
  ```
  herbloop Add Sat S Cl Cs Fs L [T|Ts] Tried N :- Tried1 is Tried + 1,
    Add {instance Cl T} S (herbloop.next Add Sat Cl Cs Fs L Ts Tried1 N).
  herbloop.next Add Sat Cl Cs Fs L Ts Tried N S :-
    if (Sat S) (herbloop Add Sat S Cl Cs Fs L Ts Tried N) (N = Tried).
  ```

*Before the cleaning* (50 lines) Gilmore built all the unions of two
disjuncts with `solutions` (whose `findall` copied the current DNF for each
union) and filtered out the trivial ones afterwards; Davis–Putnam united the
new clauses with the whole set and gave it to DPLL, which loaded it again
at each instance. 50 → 54 lines.

*Tests* (`tests/herbrand-examples.elpi`): the examples of `herbrand.ml`
(Gilmore on p1, p24, p45; Davis–Putnam on p20, p24, p29, p36, p45) all
succeed. The numbers of ground instances agree with OCaml on 6 of the 8,
and differ on p20 (49 against 19) and p29 (112 against 181): the Herbrand
universe is enumerated in another order, as Skolem functions are Elpi
constants ordered by `cmp_term` instead of names ordered by OCaml's
`compare`.

*Left.* `davisputnam'` (removal of useless instances) is not translated.

= Unification

*What it computes.* Most general unifiers of sets of term equations
(`unif.ml`).

*OCaml.* A unification algorithm on explicit substitutions with an
occurs check (`istriv`) and a final normalisation (`solve`).

*Elpi.* Nothing: Elpi's unification of first-order terms computes most
general unifiers and performs the occurs check (`X = f(X)` fails), so it is
sound for first-order logic and every procedure below uses it directly. The
variables of a problem become Elpi unification variables (`unknowns`), and
the unifier is their instantiation:

```
unify Eqs :- std.forall Eqs (e\ sigma S T\ e = pr S T, S = T).
```

*Tests* (`tests/unif-examples.elpi`): the three examples of `unif.ml` give
the OCaml results, and the cyclic problem `f(x,g(y)) = f(y,x)` fails as in
OCaml.

= Prawitz procedure and tableaux

*What it computes.* Refutation by unification on the DNF of more and more
copies of the matrix (Prawitz), and free-variable tableaux with iterative
deepening on the number of universal instantiations (`tableaux.ml`).

*OCaml.* Instantiations are explicit environments threaded through
continuations; free variables are fresh names `_k` from a counter;
`tryfind` and exceptions implement the backtracking; `deepen` catches the
failure of a depth.

*Elpi.*

- *Unification variables replace environments and counters.* Instantiating
  `all P` is `P X` with a fresh Elpi variable; closing a branch unifies two
  literals; backtracking undoes the bindings. The unification has the occurs
  check, so the procedure is sound.
- *Local hypotheses replace the list of literals of the branch.* A literal
  `P(t)` is added to the branch with `pos-on-branch "P" [t] =>` (and `~P(t)`
  with `neg-on-branch`), so it disappears when the branch is left. The
  complement of a literal is the facts of the other sign for the same
  relation, found by first-argument indexing on its name, and closing the
  branch is unifying their arguments:
  ```
  expand (A && B) Fs Bs N :- expand A [B|Fs] Bs N.
  expand (A || B) Fs Bs N :- expand A Fs Bs N, expand B Fs Bs N.
  expand (all P) Fs Bs (s N) :- expand (P X_) Fs [all P|Bs] N.
  expand (atom R As) _ _ _ :- neg-on-branch R As.
  expand (atom R As) Fs Bs N :- pos-on-branch R As => expand-next Fs Bs N.
  ```
  The clauses of `expand` are selected by indexing on the connective of the
  formula expanded, with no cuts.
- *A queue for the formulas of the branch.* The formulas still to expand
  are `Fs` followed by `Bs` reversed: a universal formula goes to the end
  of the queue by being put in front of `Bs`, where OCaml appends it to
  the list (`unexp @ [Forall(x,p)]`, a copy of the list at each
  instantiation). The order of expansion is OCaml's.
- *Search replaces continuations.* The second branch of a disjunction is just
  the next goal of the conjunction; if it fails, Elpi backtracks into the
  choices of the first branch, which is what OCaml's continuations do.
  Iterative deepening is one generic predicate, also used by MESON:
  ```
  deepen M _ G M :- G M, !.
  deepen M Next G N :- deepen {Next M} Next G N.
  ```
- *Unary bounds.* The bound of `expand` (and the number of copies of
  Prawitz) is a unary number `s (s z)`: using an instantiation is matching
  `s N` in the head, where `N > 0, N1 is N - 1` were two builtin calls
  (about 2 µs each in Elpi 3.7.1) at each universal formula expanded.
- *Prawitz with closures.* The DNF of `n` copies of the matrix is built under
  the binders of all the copies (combining the closures of the copies), then
  instantiated with fresh unknowns; `refute` picks, by backtracking, a
  complementary pair in every disjunct with one common instantiation.
- Elpi detail: input modes (`i:`) match without instantiating the caller's
  variables, so `complementary` is declared with output modes to unify.

*Third pass* (46 → 51 lines). The second pass's `tableau` tried three
clause heads before reaching a literal (each with a cut), then called
`negate` and looked the complement up in a discrimination tree on the whole
literal, and appended each instantiated universal formula to the list of
formulas. On `tab p34` it made 1 057 125 Elpi goals for 354 805 calls; the
version above makes 796 446 goals, then 680 000 with the queue (call counts
from Elpi's trace). CPU time of the procedure (`tools/bench.sh`, median of
3): `tab p34` 0.56 → 0.30 s, `tab p45` 0.35 → 0.23 s, `tab p55` 1.95 →
0.78 s.

*Fourth pass.* When the formulas to expand run out, the delayed universal
formulas are expanded in reverse order: `std.rev` bound its output, which
walks every formula of the list (see Elpi costs, binding); `expand-rev`
passes the reversed list as an argument instead. Same search (same bounds
on the 125 tests); alternated runs, 9 and 7 rounds: `tab p34` 0.34 →
0.30 s, `tab p45` 0.25 → 0.18 s.

*Tests* (`tests/tableaux-examples.elpi`). `tab` gives the OCaml bound on all
59 problems that OCaml solves within 10 s; `prawitz` gives the OCaml number
of copies on its 8 examples; `splittab` succeeds on the 59 problems, with
the same bounds as OCaml on most of them and different ones on a few
(p24, p26, p28, p34, p37, p45, p46): there each disjunct is a list of
formulas whose order, given by `cmp_term` here and by OCaml's `compare`
there, changes the order of expansion.

= Resolution

*What it computes.* Refutation by binary resolution with factoring, with
deletion of tautologies, forward and backward subsumption, and either a set
of support (`resolution`) or positive resolution (`presolution`)
(`resolution.ml`).

*OCaml.* Clauses are lists of literals with named variables; renaming apart
prefixes variable names; resolvents are built from all subsets of unifiable
literals with explicit most general unifiers; matching for subsumption is a
separate algorithm.

*Elpi.*

- *Closures replace renaming.* A clause is stored closed over its variables
  (`bind (x\ ...)`); renaming apart is applying it to fresh unknowns. A new
  resolvent is closed again by abstracting its remaining unknowns:
  ```
  close C R :- close.over {unknowns-of C} [] C R.
  close.over [] Sub C (body D) :- std.map C (subst-literal Sub) D.
  close.over [V|Vs] Sub C (bind R) :- pi x\ close.over Vs [pr V x|Sub] C (R x).
  ```
  The unknowns are collected in one walk and replaced in one substitution
  pass (`fol.elpi`).
- *Unification replaces `mgu`.* A resolvent chooses (by backtracking over
  `pick`) a set of literals of each clause and unifies them with Elpi's
  unification; all resolvents are the solutions of this relation (sixth
  pass: the clauses are passed by number, `lits N L` gives a renamed copy
  of the literals of clause `N`, and the resolvent is made rigid in one walk):
  ```
  resolvent N1 N2 R :- lits N1 L1, lits N2 L2,
    pick L1 P Rest1, pick-complementary L2 P Rest2,
    nub {std.append Rest1 Rest2} R, rigidify-literals R 0.
  ```
  `pick` enumerates the sublists in the order of all subsets but unifies
  each chosen literal at once, so the branches that cannot unify are cut
  where the former `split` built every subset before testing it.
- *Clause selection replaces the subsumption scan.* Each unused clause gets
  a number `N` and three kinds of hypotheses, added with `=>` when it is
  kept: as a subsumer, a program clause
  `pi x1 ... xn d\ subsumer L1 d N :- all-in [L2, ..., Lk] d, not (dead N)`;
  as a subsumee, its rigid instance (variables replaced by distinct
  constants `fvar "0"`, `fvar "1"`, …) with each literal indexed
  (`rlit L N`). A clause that leaves the unused list is marked `dead`.
  Forward subsumption of a new clause `D` asks `subsumer L D _` for each
  literal `L` of its rigid instance `D`: the discrimination tree on the
  first argument selects the clauses whose first literal matches `L`, Elpi
  renames them and matches the others against the literals of `D`
  (one-way, since `D` is rigid). Backward subsumption
  asks, with a fresh instance of `D`, `rlit L1 N` and then the other
  literals in the rigid instance of `N`; the clause replaced is the one of
  least rank among those found. The order of the unused clauses is kept by
  ranks: a clause added at the end has its own number as rank, one that
  replaces another takes its rank, so the queue of ranks is only popped
  and pushed.
- The given-clause loop keeps the order of the OCaml one (new clauses
  incorporated from the right); the given clause stays alive as a
  subsumer while its resolvents are incorporated (OCaml's `gcl::unused`).

*Third pass: the OCaml reference.* Harrison's set-of-support `resolution`
is defined at the end of `resolution.ml` inside an example section
(`START_INTERACTIVE` … `END_INTERACTIVE`), so the batch build of the OCaml
code, like Harrison's own, ends with the plain given-clause `resolution`
(no set of support). The timings of the first two passes compared the Elpi
set of support with that other procedure; `tools/ocaml/bench.ml` now
defines the set-of-support version and times it. On p46 both make about
the same number of given-clause steps (88 in Elpi, 106 in OCaml, which
orders its clauses differently), and the OCaml set of support takes 0.11 s
where its plain version takes 1.1 to 1.6 s: the Elpi version is 18 to 23
times slower than OCaml, not 2. In Elpi, 1.8 s of the 2.2 s go to
`incorporate`, about 1.9 ms per new clause, which is tested for
subsumption against the given clause and the 200 to 230 unused clauses
(8 µs per unused clause, filter and unification included). A fresh
instance of a closure is now made in one walk (`fresh-instance`), where
it counted the binders, built a tuple of unknowns with an `is` per
binder, and applied the closure to it.

*Fourth pass: why the third pass was 23 times slower.* The third pass
counted 1.8 s of `incorporate` over 63 808 subsumption tests, about 23 µs
each. Timed alone, in the same context (the first clause of 151 unused
ones against a new clause, 20 000 repetitions), a test takes 5.5 µs, a
fresh instance 0.1 µs. The rest was elsewhere: of the 1.54 s of
`incorporate` on p46, 0.71 s went to the forward scans (975 scans of 150
to 230 clauses, about 5 µs per clause, filter included) and 0.51 s to
`replace` (555 calls, 0.9 ms each). `replace` rebuilds the unused list up
to the clause it replaces, and binding a unification variable walks the
bound term: each new cell `[unused M C|R]` walked the closure `C` (Elpi
costs: 3.1 ms to bind a variable to a list of 20 000 numbers, 33 µs per
cell to rebuild a list of elements of 200 numbers, against 0.6 µs for
small ones). The same walk happened at each given-clause step on
`Used1 = [Cl|Used]`, which walked all the used clauses.

*Fourth pass: the changes*, each measured alone (`tools/bench.sh`, median
of 5) and kept only if it paid; each keeps the given clauses of the third
pass (the given clause, as a rigid instance, and the number of used clauses
are printed at each step and compared on all the tests):

- subsumption by clause selection: p46 2.31 → 1.45 s, p34 unchanged;
- resolvents by `pick` instead of `split`: p46 1.45 → 1.20 s;
- the unused list holds clause numbers, the closures being hypotheses
  `closure N Cl`: p46 1.20 → 0.68 s;
- the used list passed as an argument instead of bound (`Used1 =
  [Cl|Used]`): p46 0.68 → 0.58 s, p34 0.14 → 0.12 s.
- ranks instead of rebuilding the unused list in `replace` (253 of the 555
  kept clauses of p46 replace one, each rebuilding about 150 cells, and
  the others were appended): p46 0.58 → 0.39 s, p34 unchanged.
- the new clause passed to the subsumer clauses as an argument instead of
  added as `in-new` facts (adding 3 or 4 facts to a predicate with a
  discrimination-tree index cost 5 to 16 µs per test, measured in place):
  p46 0.58 → 0.50 s (alternated runs, 9 rounds, load 7 to 9);
- the used clauses passed to the resolvent search by head matching
  instead of bound by `std.mem`: p46 0.55 → 0.49 s and 0.46 → 0.43 s in two
  series of 9 alternated rounds.
- resolvents returned rigid (unknowns bound to `fvar "0"`, `fvar "1"`, …)
  and closed only when kept (`close-rigid`), the forward test working on
  the rigid form directly: p34 0.123 → 0.103 s, p46 unchanged (0.435 against
  0.438 s, 11 alternated rounds).

Tried and dropped (no measurable gain): a two-list queue alone, with
`replace` still rebuilding the list (0.68 s either way), and excluding
dead clauses from the backward candidates before the scan of `replace`.

*Before the cleaning* (55 lines) every subsumption test against the
unused clauses ran the unification, closing a clause took a search and a
copy through a hypothetical clause per variable, and `replace` bound its
output in the clause head before its test (see "Where the time goes"). 55 → 71 lines.

*Tests* (`tests/resolution-examples.elpi`): `resolution` succeeds on the
problems that the OCaml code solves within 30 s among those tried
(davis_putnam_example, p18, p20, p24, p26, p29, p34, p36, p46) and
`presolution` on p20 and p34; p38, p43, p45 and Łoś take over 30 s in OCaml
and are not tested.

= Horn clauses and Prolog

*What it computes.* `prolog.ml`: backchaining on Horn clauses with
iterative deepening (`hornprove`), and Harrison's Prolog interpreter
(`simpleprolog`, `prolog`: rules parsed from strings, a goal, the
bindings of its variables).

*What a faithful port means here.* Elpi is a Prolog. Harrison's
interpreter is kept, as a program over formulas (the book explains
Prolog by writing one); its machinery is Elpi's: a rule is a closure over
its variables, renamed by taking a fresh instance (Elpi unknowns), its
head is unified with the goal by Elpi's unification, the choice of a rule
is Elpi's backtracking (`std.mem`), and the depth bound is a counter
(`-1` for none). Beside it, `elpi-prolog` runs the same rules directly:
each rule becomes an Elpi program clause
`pi x\ holds Head :- std.forall Body holds` added with `==>`, and the
goal is an Elpi query. It still interprets Harrison's encoding: the rules
are formulas parsed at each query, all clauses are clauses of one generic
predicate `holds` over Harrison's terms, and each body is run by
`std.forall`. The same sort written as plain Elpi clauses (Peano numbers,
predicates `perm`, `delete`, `sorted`, `le`: `tools/plain-sort.elpi`) is
what Elpi does by itself, about 38 times faster than Harrison's OCaml
interpreter (see the timings).

*Elpi.* `hornify` and `hornprove` follow the OCaml (Skolemise, clauses,
contrapositives, deepen); `parserule` reads `head :- body`; the free
variables of the goal become unknowns whose values are printed as
equations, as in `prolog`.

*Tests* (`tests/prolog-examples.elpi`, 10): `hornprove` on p32 (depth 8,
as OCaml), its failure on a non-Horn clause; `simpleprolog` on `<=`
(proved and not proved), `prolog` on a successor goal, four `append`
queries and Harrison's permutation sort; both the interpreter and
`elpi-prolog`, with the same answers as OCaml up to the names of unbound
variables (OCaml `_3`, Elpi an unknown).

*Left.* Nothing. One sort (`tools/bench-sort.sh`, one E-core) takes
17.3 ms with Harrison's OCaml interpreter (16.4 ms of it is the search, the
rest parsing the rules and the goal), 22.2 ms with `elpi-prolog`, 0.46 ms
as plain Elpi clauses; 0.058 s with the Elpi interpreter `prolog`.

= MESON

*What it computes.* Model elimination in Loveland's MESON form: Prolog-style
search over the contrapositives of the clauses with ancestor resolution,
iterative deepening on the number of inferences, repetition checking and
Harrison's divide-and-conquer splitting of the budget (`meson.ml`).

*OCaml.* Contrapositives are data, renamed at each use with a counter;
the instantiation is an explicit environment; continuations and exceptions
implement the search.

*Elpi.* MESON is Prolog with ancestor resolution, and Elpi is a Prolog:

- *Program clauses replace rule data and renaming.* Each contrapositive
  becomes an Elpi clause `pi x1 ... xn\ contra Concl Asms`, added with `=>`
  for the proof; Elpi renames its variables at each use and unifies its head
  with the goal (with occurs check).
- *Local hypotheses replace the ancestor list*: `ancestor G =>` around the
  proof of the assumptions of a rule.
- *Search replaces continuations*; failure replaces the exceptions. The
  whole prover:
  ```
  mexpand _ N _ :- N < 0, !, fail.
  mexpand G _ _ :- ancestor A, A == G, !, fail.
  mexpand G N N :- ancestor A, complementary G A.
  mexpand G N M :- contra G Asms, N1 is N - {std.length Asms},
    ancestor G => mexpands Asms N1 M.
  ```
  with `mexpands` splitting the goals and the budget in two halves as in
  OCaml.
- The contrapositives are computed once under the binders of the clause set
  (a closure) and each is closed into its `pi` clause (`close-rule`).

*Tests* (`tests/meson-examples.elpi`): the 59 problems of `meson.ml` that
OCaml solves within 20 s give the OCaml depths (compared up to the order of
the disjuncts).

= Skolemising a set of formulas

*What it computes.* `skolems.ml`: Skolemisation of several formulas
together, with fresh Skolem functions shared by the whole set (used to
add definitions to a theory).

*OCaml.* Renames the existing functions `f` to `old_f` so that the new
names `f_y` cannot clash, then threads the list of used names.

*Elpi.* Skolem functions are fresh constants (eigenvariables, see
Skolemisation), which cannot clash with any existing symbol, so the
`old_` renaming has nothing to do and is left out (a comment says so); the
counting of the existentials and the threading are as in OCaml.

*Tests* (`tests/skolems-examples.elpi`, 2): Harrison's two examples,
identical to OCaml up to the names of the Skolem functions and the `old_`
prefixes.

*Left.* Nothing.

= Equality axioms

*What it computes.* `equal.ml`: the equality axioms of a formula
(reflexivity, a form of transitivity, a congruence axiom per function
and predicate symbol), so that provers without equality (MESON) can
prove formulas with it (`equalitize`).

*OCaml.* Builds the axioms over variables `x1, …, xn`, `y1, …, yn`, and
collects the symbols in sets.

*Elpi.* The congruence axioms are built under Elpi binders
(`forall-n`); the symbols are sorted by (arity, function before
predicate, name) to give the axioms in the order of OCaml's sets (a
comment says why).

*Tests* (`tests/equal-examples.elpi`, 7): the congruence axioms of `f/3`,
`+/2`, `P/2`; `equalitize` and MESON on ewd (depth 6), wishnu (16, 16)
and a congruence-closure example (8), and a formula without equality
left unchanged: all as OCaml (the formulas up to the names of bound
variables).

*Left.* Nothing.

= Congruence closure

*What it computes.* Validity of universal formulas built from equations, by
congruence closure on the ground terms of each disjunct of the Skolemised
negation (`cong.ml`).

*OCaml.* A union-find structure (`equate`, `canonize`) in finite partial
functions, with a map from each class to the applications that use it
(predecessors); merging two classes re-examines the pairs of predecessors.

*Elpi.*

- *Unification replaces union-find.* Each subterm gets an Elpi unification
  variable for its class (a hypothesis `class-of T C`); merging two classes
  is unifying their variables, two terms are equivalent when their class
  variables are identical (`==`).
- *The signatures update themselves.* The signature of an application,
  `fn F [C1, ..., Cn]` with the classes of its arguments, contains the class
  variables, so a merge changes every signature using the merged classes;
  congruence is a three-line fixpoint:
  ```
  congruence Sigs :- std.mem Sigs (pr C S), std.mem Sigs (pr D S1), S == S1,
    not (C == D), !, C = D, congruence Sigs.
  congruence _.
  ```
- *Tried and not kept: a CHR rule.* The congruence rule
  `rule (same-sig C S) \ (same-sig D S1) | (S == S1) <=> (C = D)` works on
  terms built outside any `pi`, but here the Skolem constants are
  eigenvariables (`pi`-bound names, see Skolemisation), and Elpi's CHR
  places the constraints it compares in disjoint name contexts, so two
  signatures mentioning the same Skolem constant never compare equal. The
  fixpoint above is as short and has no such restriction.

*Tests* (`tests/cong-examples.elpi`): the two examples of `cong.ml` (valid
and not valid) and two small ones.

= Rewriting and orderings

*What it computes.* Normal forms by top-down rewriting with a list of
equations (`rewrite.ml`), and the lexicographic path order used to orient
equations (`order.ml`).

*OCaml.* `term_match` computes a matching substitution, applied with
`tsubst`; the precedence is a function computed from a list of symbols.

*Elpi.*

- *Equations are program clauses.* `l = r` with variables `x1 ... xn`
  becomes the clause `pi x1 ... xn\ rw l r`, added with `=>`. The first
  argument of `rw` has input mode, and an input argument is matched, not
  unified: a call `rw T R` is one-way matching of `l` against `T`, the
  renaming of the clause variables is Elpi's, and the clauses are tried in
  the order of the equations, as in OCaml:
  ```
  rewrite T R :- rw T T1, !, rewrite T1 R.
  rewrite (fn F As) R :- !, std.map As rewrite Bs, rewrite.root (fn F Bs) R.
  rewrite T T.
  rewrite.root T R :- rw T T1, !, rewrite T1 R.
  rewrite.root T T.
  ```
  Once the arguments are normal only the root can still rewrite, so the
  normal form is OCaml's, which instead rewrites the new term again from
  the root (`if tm' = tm then tm else rewrite eqs tm'`). The second
  pass made a step fail on normal terms, to avoid that comparison; this
  third version is shorter and as fast (CPU time of `complete`, best of 7
  alternated runs: 0.36 s before, 0.37 s after: no measurable change).
- *The precedence is clauses* `bigger F G` built from the weight list, and
  the variables of the terms compared are marked by `var-c`: eigenvariables
  by hypotheses, the numbered variables of completion by a clause.

*Tests* (`tests/rewrite-examples.elpi`, `tests/completion-examples.elpi`):
3 × 2 + 4 in successor notation rewrites to 10; the book's checks that the
path order refuses `f(x,x,x) > g(x,y)` and orients associativity.

= Knuth–Bendix completion

*What it computes.* Completion of a set of equations into a confluent,
terminating rewrite system, with deferral of the equations that cannot be
oriented, then interreduction (`completion.ml`).

*OCaml.* Equations carry named variables, renamed apart by numbering
(`renamepair`); critical pairs come from an explicit unification
(`fullunify`) at each non-variable position (`overlaps`, `listcases`).

*Elpi.*

- *Closures replace renaming.* The rules are kept closed by their
  quantifiers (`all x\ ...`): an instance by fresh unknowns renames apart.
  Vacuous quantifiers are dropped with a matching pattern: `all (_\ F)` only
  matches a body that does not use the variable.
- *Pending critical pairs have numbered variables.* Once a critical pair is
  found, its unknowns are bound to `var-n 0`, `var-n 1`, … in one walk
  (inside the `findall` of the pairs, so the binding is undone for the next
  solution). Such a pair is a plain term: normalising and orienting it need
  no binders. Most pairs normalise to trivial equations; only the few that
  become rules are closed over their variables.
- *Unification and search replace `overlaps`.* A non-variable subterm and
  its context (a λ-term `x\ C[x]`) are the solutions of a relation, and the
  critical pairs are all its solutions where the subterm unifies with the
  other left-hand side:
  ```
  overlap (fn F As) S (x\ fn F (C x)) :- overlap-args As S C.
  overlap (fn F As) (fn F As) (x\ x).
  crit1 E1 E2 Ps :- solutions (p\ sigma L1 R1 L2 R2 S C P\
    instance-eq E1 L1 R1, instance-eq E2 L2 R2,
    overlap L2 S C, L1 = S, p = atom "=" [C R1, R2], number-eq p) Ps.
  ```
  The input mode of `overlap` makes it fail on unknowns, which excludes the
  variable positions.
- *Each new rule joins the program.* The rules of the current system are
  program clauses (`rw`, indexed by a discrimination tree on the left-hand
  side); a new rule is added with `=>` for the rest of the completion, so the
  others are not rebuilt and assumed again at each critical pair:
  ```
  completing Eqs Def [E|Cs] R :- orient E E0, !,
    if (trivial-eq E0) (completing Eqs Def Cs R)
       (close-eq E0 E1, std.map [E1|Eqs] (critical-pairs E1) Pss, std.flatten [Cs|Pss] Cs1,
        rule-of E1 R1, R1 => completing [E1|Eqs] Def Cs1 R).
  ```
- The two lists of critical pairs are merged in the order of their pairs,
  as in the port before the cleaning. Setifying them first, as Harrison's
  `union` does, changes the order in which pairs are processed: group
  theory then completes to 31 equations instead of OCaml's 32.

*Before the cleaning* (58 lines) all the rules were rebuilt and assumed
again for each of the 1607 critical pairs of group theory, and each closing
searched and copied once per variable. 58 → 62 lines.

*Second pass* (62 → 83 lines, with `order.elpi` 19 → 24 and
`rewrite.elpi` 11 → 16). In group theory, closing each of the 1 607
critical pairs (collecting its unknowns, then rebuilding it under one `pi`
per variable) took 73 % of the time of the critical pairs, and orienting
under `pi` with `var-c` hypotheses about as much as the critical pairs.
Numbering replaces the closing; `rewrite` no longer compares the old and
new arguments at each level, and `lpo-gt` applies a partial application
instead of a lambda capturing the term (see "Where the time goes"). The
order of the pending pairs, and so the result, are unchanged (the tests
compare the systems with OCaml's).

*Tests* (`tests/completion-examples.elpi`): the critical pairs of
`f(f(x)) = g(x)` (2, as OCaml); group theory completed without
interreduction (32 equations, as OCaml; checked) rewrites the book's test term to
`z`; `complete_and_simplify` gives the same systems as OCaml, equation for
equation, on group theory (10 equations), the inverse property (3), central
groupoids (3), K&B example 9 (8) and example 7 (3).

*Left.* Nothing (`equal.ml` and `paramodulation.ml`, once left, have their own sections).

= Equality elimination (Brand)

*What it computes.* `eqelim.ml`: Brand's transformation, which turns the
clauses of a formula with equality into clauses without the congruence
axioms (E-, S- and T-modifications), and `bmeson`, MESON on the result.

*OCaml.* Each modification picks a name for each new variable
(`variant "w"`), and the S-modification merges its clauses as sets.

*Elpi.*

- *New variables are binders.* A clause is a closure over its variables;
  the E- and T-modifications put each new variable `w` under a new
  `pi w\` binder, and a closure of closures is flattened (`join-inst`).
  No name has to be invented.
- The S-modification (all orientations of the equations) is a list, not a
  set: a duplicate clause would only give MESON the same rule twice; the
  tests compare up to the order of the clauses.
- The clauses then go to MESON (`meson.elpi`) as they are.

*Tests* (`tests/eqelim-examples.elpi`, 12): the modifications and `brand`
on one clause (as OCaml, up to the order of the clauses), the two MESON
examples of the file (depths 13 and 4, 3, 9, 3, 2, 7), `bmeson` and
`emeson` (MESON with the equality axioms) on ewd (9; 6), wishnu (25, 25;
16, 16) and two group-theory problems (17, 19): depths identical to OCaml.
`bmeson` is 3 times faster in Elpi than in OCaml on the long problems
(wishnu 2.8 against 9.1 s, the group problems 7 against 18 s and 22
against 62 s), not measured why.

*Left.* Nothing.

= Paramodulation

*What it computes.* `paramodulation.ml`: the given-clause loop of
resolution with a second rule, paramodulation (rewriting a literal of one
clause with an equation of another, at a subterm unified with one side).

*OCaml.* `overlapl` and `overlapc` list the rewrites of a clause with an
equation either way round; `paraloop` is the resolution loop with the new
clauses of both rules.

*Elpi.* A paramodulant is found by search, as the resolvents are: an
equation of one clause and its direction (`pick-eq`), a literal of the
other, a non-variable subterm of it (`overlap` of `completion.elpi`)
unified with the side of the equation by Elpi's unification; the
alternatives are the backtracking of `solutions`. The loop is the one of
`resolution.elpi`, which now takes the rule as a predicate on the given
clause and the list of used clauses, so that the new clauses come in
Harrison's order (all the resolvents, then all the paramodulants).

*Tests* (`tests/paramodulation-examples.elpi`, 4): the book's example and
three more, all proved as by OCaml, with 13, 17, 15 and 16 given clauses
(OCaml 12, 16, 15, 16; the input clauses come in another order, as in
resolution). Neither proves wishnu within minutes.

*Left.* Nothing.

= Decidable subsets of first-order logic

*What it computes* (`decidable.ml`, chapter 5 of the book). Validity in
the AE fragment by ground instances over the constants (`aedecide`), the
same after miniscoping (`wang`), the valid Aristotelian syllogisms, validity
in all models of a given size (`decide_finite`), the finite model property
procedure `decide_fmp` (MESON with a fixed depth, then a model of that
size, alternately) and monadic formulas (`decide_monadic`, models of size
$2^k$).

*OCaml.* `aedecide` substitutes all tuples of constants into the clauses
and calls DPLL; `miniscope` pushes each quantifier into the disjuncts of a
DNF, with `fv` tests; `decide_finite` builds all interpretations (all
functions and predicates on $1..n$ as finite maps) and evaluates the
formula in each one.

*Elpi.*

- *Instances are applications.* The clauses of the Skolemised negation are
  a closure (fol.elpi), each tuple of constants is applied to it; the
  ground clause sets go to `dpll` of dp.elpi.
- *Miniscoping moves the binder.* The DNF of the body `P x` is computed
  under `pi x`; a literal that does not use `x` matches the pattern
  `(_\ L)`, so the split is a clause head, not a free-variable test:
  ```
  split-uses (x\ [L0 | Ls x]) Yes [L0|No] :- !, split-uses Ls Yes No.
  split-uses (x\ [L x | Ls x]) [L|Yes] No :- split-uses Ls Yes No.
  ```
- *Finite models are searched lazily.* An interpretation is a set of local
  hypotheses `fun-value F Vs V` and `pred-value P Vs B`, one per symbol and
  tuple of the domain, whose values are unknowns; the evaluation of the
  formula chooses a value for an entry the first time it needs it, and
  backtracking tries the others. `decide-finite N F` is
  `not (Hs ==> holds N {generalize F} ff)`: the search for a countermodel,
  where OCaml enumerates all interpretations ($2^(n^k)$ per predicate of
  arity $k$) and evaluates each. Bound variables get their values as
  hypotheses `value x V` under `pi x`.
- The 256 syllogisms are the solutions of one clause (`syllogism`), and
  their English reading is a match of the four premiss shapes.
- `limited-meson` is `proves-false N` of meson.elpi under the
  contrapositive clauses, without deepening.

*Tests* (`tests/decidable-examples.elpi`, 16 examples, results identical to
OCaml's): the Skolemised negation of Łoś's example has 4 constants and no
other function; `aedecide` on Łoś's example and the three group/bigger
examples (one not valid); miniscoping of p18 and of the book's formula
(same DNF as OCaml; the order of the conjuncts and disjuncts differs, as
Harrison's sets order bound variables by name and ours by creation);
`wang`; the 15 valid syllogisms and the 24 with non-empty terms (same
sentences in the same order); `decide_fmp` (one valid, one not);
`decide_monadic`; the three MESON checks of the claimed equivalences (same
depths). Left out: the prenex forms printed by the book only to show their
size.

= Quantifier elimination and dense linear orders

*What it computes* (`qelim.ml`). The generic lifting of a procedure that
eliminates one existential quantifier from a conjunction of literals to
whole formulas (`lift_qelim`, after miniscoping), an NNF with a literal
modifier that splits the negation of a case split (`cnnf`), and the
elimination for dense linear orders without end points (`quelim_dlo`).

*OCaml.* `qelift` carries the list of the variables in scope; at
`Exists(x,p)` it normalises the body, splits it into disjuncts and passes
`Exists(x, conjuncts using x)` to the basic procedure, which substitutes for
the named variable `x`.

*Elpi.*

- *The eliminated variable is an eigenvariable.* The body is processed
  under `pi x`, and the result is bound to a variable outside the scope of
  `x`: Elpi refuses the binding if `x` is still there, so the procedure
  cannot silently leave it. The basic procedure gets the eigenvariable and
  the conjunction instead of an `Exists` term (`qfn`).
- The variables in scope are a list of terms: the eigenvariables, innermost
  first, then the free variables `fvar N` (Harrison's `vars`, used by the
  orders of cooper and complex).
- `dlobasic` replaces `x` by the other side of an equation by `copy x Y =!=>
  copyf` (the substitution of fol.elpi); with no equation it takes the
  lower and upper bounds of `x` apart by matching `L < X` and `X < R`.

*Tests* (`tests/qelim-examples.elpi`): all 31 `quelim_dlo` examples of
`qelim.ml` (7 of the text, 24 more), results identical to OCaml's
(`tests/qe-check.elpi` would also accept a result equal up to the order of
conjuncts and disjuncts, and says so; none needed it).

= Numbers in chapter 5

From `cooper.ml` on, Harrison's code computes with OCaml's arbitrary
precision numbers (`Num`: big integers and rationals); Elpi has 63-bit
integers (and floats) only, and its integer operations wrap around without
warning past $2^62$. Before porting, the sizes of the numbers were measured
on the book's examples (`tools/num-sizes.sh`): Harrison's library is built
with a prelude (`tools/ocaml/numwatch.ml`) that shadows the operations of
`Num` by versions recording the size in bits of each result (numerator and
denominator, reduced) and of the products that rational arithmetic on
machine integers forms before reducing ($a/b + c/d$ needs $a d$, $c b$ and
$b d$); then the example sections of each file are run (all of them, the
book's text and Harrison's further tests, each file in under 25 minutes),
and each example of `complex.ml` alone (`tools/ocaml/numsize.ml`, 60 s
each).

#table(
  columns: 4,
  [*File*], [*operations*], [*largest result*], [*largest raw product*],
  [`cooper.ml`], [5.4 M], [12 bits], [13 bits],
  [`complex.ml`], [4.9 M], [635 bits], [637 bits],
  [`real.ml`], [0.65 M], [28 bits], [30 bits],
  [`grobner.ml`], [0.46 M], [20 bits], [22 bits],
  [`geom.ml`], [15 M], [29 bits], [31 bits],
  [`interpolation.ml`], [0.03 M], [9 bits], [11 bits],
  [`combining.ml`], [0.09 M], [9 bits], [11 bits],
)

In `complex.ml` only three examples, all among Harrison's further tests (none
in the book's text), go past 62 bits: the uniqueness of the circumcentre
with two centres (`~(forall x1 y1 x2 y2 x3 y3 x0 y0 x0' y0'. ...)`, 72
bits) and the two examples inspired by Cardano's formula (`forall m n x u t
cu ct. ...`, 635 bits; `forall m n x u t. ...`, 67 bits). All the others
stay under 23 bits.

*Decision: exact arithmetic, as Harrison* (`num.elpi`, `bignum.elpi`).
A number is an Elpi integer while it fits, and a big integer when it does
not: every operation that can overflow (sum, difference, product,
negation, reading a numeral) is checked, and when the check fails the
operation is done again on big integers. Rationals are pairs numerator /
positive denominator without common factor, reduced by gcd before
multiplying: `q N D` when both are Elpi integers, `qb N D` (big integers)
otherwise, so that each number has one form. Big integers are a sign and
the list of the digits of a natural number in a base, least significant
first (after the natural numbers of `limitations.elpi`: conversions, sum,
product, decimal form), with difference, Euclidean division (a digit of
the quotient found by bisection), gcd and order added. Elpi's integers
have 63 bits natively, 31 bits in WebAssembly and 32 bits in JavaScript,
and wrap around silently in all three: the overflow checks are tests that
hold for any width (a sum has overflowed exactly when it does not move in
the direction of the sign of the addend; a product is checked by dividing
it back), the base is $10^9$ with 63 bits and $10^4$ otherwise (a digit
times a digit plus a carry must fit; the width is found by a test), and no
integer literal reaches $2^30$ (the browser's parser rejects them). The
clauses of the operations on natural numbers end their tests by a cut:
without it Elpi keeps a choice point after each, and with it every
intermediate number (the circumcentre example took 456 MB before the cuts,
86 MB after; the first Cardano example 7.2 GB before, 6.1 GB after: most
of its memory is kept elsewhere, cause not found).

The three examples past 62 bits now give OCaml's results
(`tools/ocaml/complexbig.ml`): the circumcentre (true) in 25 s natively
(OCaml 1.2 s), the second Cardano example (true) in 0.2 s (OCaml
0.01 s), both in `tests/complex-examples.elpi`; the first Cardano example
(false, 635 bits) in 13 minutes and 6.1 GB (OCaml 0.8 s and 9 MB), in
`tests/complex-slow.elpi`, which `test.sh` does not run: in a profile of
its first 40 s, 10 321 products of numbers of up to 22 digits in base
$10^9$ took 21 s, about 2 ms each. In the browser (base $10^4$, Node
with the page's runner) the circumcentre takes 148 s in WebAssembly and
381 s in JavaScript, the second Cardano example 1.3 s and 4.0 s; the
results are the same.
On the other examples the numbers stay small: the checks were already
there, and the cost of the exact arithmetic is the form `q N 1` of
integers in Presburger arithmetic (as `Num` in `cooper.ml`). Median of 5
runs on one core, before and after: the stamp problem of `cooper.ml`
13.55 s and 14.87 s (10 % slower; OCaml 1.14 s); the other benchmarks of
chapter 5 within the spread (complex quadratic 1.85 and 1.80 s, polytest
0.288 and 0.284 s, real quadratic 5.10 and 5.13 s, grobner 0.270 and
0.258 s, wu 0.575 and 0.595 s).
In terms, a number stays a
constant whose name is its decimal form (`fn "-1/2" []`), as in Harrison's
code, so that terms are ordered (in sets) and printed as there. Reading a
numeral tests its first character before anything else; a regular
expression to recognise numerals (or to look for the slash of a rational)
made the stamp problem of `cooper.ml` 1.3 times slower (33 s against 25 s), so
Presburger arithmetic, whose numerals are integers, reads them without the
test for a slash (`int-numeral`).

= Presburger arithmetic: Cooper's algorithm

*What it computes* (`cooper.ml`). Quantifier elimination for linear
arithmetic over the integers (`integer_qelim`) and the natural numbers
(`natural_qelim`, by relativising the quantifiers to $x >= 0$): atoms are
put in the canonical form `0 < c1 * x1 + (... + k)`, `0 = ...` or
`divides(c, ...)`, the coefficient of the eliminated variable is made one,
and `exists x. P` becomes a finite disjunction over the "minus infinity"
form of `P` and the points of the B-set shifted by $1..d$.

*OCaml.* Canonical linear terms are terms with numerals as constants
(`Fn("3",[])`), read and written at each operation; `Var x` is compared by
name; every function on formulas recurses through `Not`, `And`, `Or` and
matches the atoms whose first variable is `x`.

*Elpi.*

- Same canonical terms (the variables are eigenvariables and `fvar`s,
  ordered by the list of variables in scope, `earlier`), same numerals as
  constants (see "Numbers in chapter 5").
- The functions that look for `x` match the canonical form in their head
  and compare the variable with `==`:
  ```
  minusinf X (atom "<" [fn "0" [], fn "+" [fn "*" [PM1, Y], _]]) F :- Y == X, !,
    if (PM1 = fn "1" []) (F = bot) (F = top).
  ```
- `cooper` gets the eigenvariable `x` (qelim.elpi): whatever it returns is
  bound outside the scope of `x`, so a missed occurrence of `x` would be an
  error, not a wrong formula.
- `relativize` puts the restriction under the binder: `all x\ R x --> P x`.
- `evalc` takes the reader of numerals as a parameter (rationals in general,
  integers here).

*Tests* (`tests/cooper-examples.elpi`): all 51 examples of `cooper.ml`
outside comments (5 + 4 of the text, 42 more), results identical to OCaml's.
The two "stamp problem" examples with `exists l` take 20 s and 83 s in Elpi
(0.74 s and 2.85 s in OCaml; test runs, not pinned): the formula after the last elimination has
122 000 atoms, and the final `evalc` alone takes 6 s.

= Complex quantifier elimination

*What it computes* (`complex.ml`). Quantifier elimination for the
complex numbers (algebraically closed fields of characteristic 0). Atoms
become `p = 0` with `p` a canonical polynomial: `c + x * q`, `x` the first
variable of the list in scope, `c` and `q` in the later variables. For
`exists x` over a conjunction of equations and inequations, `cqelim` takes
the equation of least degree in `x`, splits on whether its head coefficient
is zero, reduces the other equations by pseudo-division, and in the end asks
whether the last equation divides a power of the product of the
inequations. The known signs of polynomials (zero, nonzero, positive,
negative, modulo a constant factor) are threaded through the recursion.

*OCaml.* The signs are an association list `sgns` passed to every
function and returned by `assertsign`; a contradiction raises
`Failure "assertsign"`, caught by `cqelim`; `split_zero` takes the two
continuations as functions of the new list.

*Elpi.*

- A known sign is a local hypothesis `sign-of P S` (`P` monic). Assuming a
  sign runs the continuation under one more hypothesis; the newest one comes
  first, so it hides the older (a nonzero polynomial made positive), which
  Harrison's `subtract` removes:
  ```
  assertsign P S K F :- monic P P1 Swf, swap Swf S S1,
    if (sign-of P1 S0) true (S0 = S1), !,
    (S1 = S0 ; S0 = sign.nonzero, (S1 = sign.pos ; S1 = sign.neg)), !,
    sign-of P1 S1 =!=> K F.
  ```
  No list is passed around: the continuations of `split_zero` are goals.
- The contradiction is failure of `assertsign`, tested with `if`.
- Numbers: rationals from `num.elpi`, numerals read and written at each
  operation as in Harrison's code; integer sums and products skip the gcd.

*Tests* (`tests/complex-examples.elpi`): the 64 examples of `complex.ml`
outside comments that stay within 63 bits, and its 7 polynomial identities
(`polytest`); all results identical to OCaml's. The three examples that
need larger numbers (see "Numbers in chapter 5") stop with "arithmetic
overflow". Slowest: the identity with tenth powers (25 s in Elpi, 1.1 s in
OCaml) and example 32 (3.6 s; 0.12 s): Elpi's arithmetic on numerals costs
about 15 microseconds an operation (reading the decimal string, the checked
operation, writing it back).

= Real quantifier elimination: Cohen–Hörmander

*What it computes* (`real.ml`). Quantifier elimination for the real
numbers. For `exists x. P`, the sign matrix of the polynomials of `P` (their
signs at their roots and on the intervals between them) is built
recursively: the polynomial `p` of highest degree is replaced by its
derivative `p'` and the remainders of `p` by `p'` and by the others, whose
matrix is computed first (after case splits on the signs of their head
coefficients); the signs of `p` are deduced from it (`dedmatrix`). `P`
holds for some `x` if it holds on some row.

*OCaml.* Continuations everywhere: `casesplit` and `matrix` take the
continuation that receives the finished matrix; an impossible matrix
raises `Failure` in `inferisign`, caught by the innermost `matrix` with no
polynomial left, which returns false for that case.

*Elpi.*

- Signs as in `complex.elpi`: local hypotheses for the rest of the case.
- The continuations that take a matrix are partial applications of named
  predicates (`dedmatrix (matrix.cont I Cont)`, `insert-column N S Cont`),
  and an impossible matrix is a failure:
  ```
  matrix _ [] Cont F :- !, if (Cont [[]] F0) (F = F0) (F = bot).
  ```
  which catches exactly what Harrison's `try` catches: the failures of the
  continuations, called from there.
- Harrison's merge sort (`hsort`) is kept to choose the polynomial of
  highest degree: among several, the one it puts first.
- Memory: while a choice point is left, Elpi keeps every binding on its
  trail, so all intermediate results stay in memory. `casesplit` (on its
  list of polynomials) and `onatoms` of prop.elpi (on the formula) are
  indexed so that no clause is left to try: the rotation example of
  `geom.ml` ran out of 4 GB in 3 minutes before; after, it takes 63 MB and
  452 s (OCaml: 8 MB and 14 s). For the same reason the tests run each procedure
  in a search of its own (`alone`, a `std.findall`), as the harness keeps a
  choice point around each example.
- The group example: `completion.elpi` gives closed equations; `grpform`
  opens the binders and names the variables in order of first occurrence,
  as Harrison's names are, then `generalize` and `relativize`. With
  another order of the quantifiers, one conjunct needs numbers past 63 bits
  (big integers of `bignum.elpi`).

*Tests* (`tests/real-examples.elpi`): the 10 examples of `real.ml` and the
group example; all results identical to OCaml's. Elpi is 20 to 45 times
slower (for example 5.6 s against 0.26 s for the quadratic, 6.7 s against
0.18 s for the group example). Not ported: the variant with `monicize`
defined in an interactive section of `real.ml` (not in the batch build).

= Gröbner bases

*What it computes* (`grobner.ml`). A decision procedure for universal
formulas over the complex numbers: each disjunct of the DNF of the negation
is a conjunction of equations and inequations, inequations become equations
by Rabinowitsch's trick ($p != 0$ iff $1 - v p = 0$ for a new $v$), and the
conjunction is unsatisfiable when 1 reduces to 0 by the Gröbner basis of
the equations (Buchberger's algorithm).

*OCaml and Elpi.* Plain data and functions: a polynomial is a list of
monomials, largest first; a monomial a coefficient and the exponents of
the variables. The port keeps the structure; OCaml's failures (a monomial
that does not divide another, in `reduce1`, with `tryfind` over the basis)
are failures, the search for the first polynomial that reduces a monomial
is `std.mem Pols P, reduce1 CM P R, !`. Elpi binders have no names:
`specialize` names the variables it frees `x`, `x'`, ... (no example of the
file has a quantifier).

*Tests* (`tests/grobner-examples.elpi`): the 20 examples of `grobner.ml`;
results identical to OCaml's, and so are the traces of Buchberger's
algorithm (the 465 lines "N basis elements and M pairs"). The procedure is
fast on these examples in both languages: the longest takes 0.44 s in Elpi
(0.003 s in OCaml).

= Geometry theorem proving

*What it computes* (`geom.ml`). Geometric predicates (collinear,
parallel, perpendicular, equal lengths, midpoint, intersection) as
polynomial equations on the coordinates of the points; checks that they
are invariant under translation, rotation, scaling and shearing (by
`grobner_decide`); `originate` puts the first point at the origin and the
second on the x axis; Wu's method (`wu`) triangulates the hypotheses
(`triangulate`) and reduces the conclusion by the triangular set
(`pprove`), giving the nondegeneracy conditions under which the theorem
holds (Simson's line, Pappus).

*OCaml and Elpi.* A point `a` is a free variable; its coordinates are the
free variables `a_x` and `a_y`, names made by string concatenation in both
languages. Harrison's substitutions (`subst` with finite partial functions)
are lists of local copy rules:
```
coordinate.atom (atom A Args) G :- coordination A S, !,
  std.map2 {std.iota {std.length Args}} Args coordinate.rules Rss, std.flatten Rss Rs,
  (Rs =!=> copyf {parse S} G), !.
```
`wu` uses the canonical polynomials of `complex.elpi` (`pdivide`,
`coefficients`, `head`) in the order of variables given by the user.

*Tests* (`tests/geom-examples.elpi`): all the examples of `geom.ml`: the
coordinate form, the 28 invariance checks, the real quantifier elimination
of the rotation example, the three `originate` examples and Wu's method on
Simson's theorem (twice) and Pappus' theorem; results identical to OCaml's
(the nondegeneracy conditions as the same list). Times: the rotation
example 452 s in Elpi against 14 s in OCaml, Wu's method on Simson's
theorem without zeros 39 s against 1.7 s. A first version of `wu` missed
that Harrison's `union` turns its arguments into sets: it repeated
conditions; the test caught it.

= Craig interpolation

*What it computes* (`interpolation.ml`). Given $p$ and $q$ with $p and q$
unsatisfiable, an interpolant $c$: $p => c$ and $q => not c$ are valid and
$c$ only uses the symbols common to $p$ and $q$ (the proof of Kreisel and
Krivine). Propositional (`pinterpolate`: each atom of $p$ only is
eliminated by $r[bot slash a] or r[top slash a]$); universal closed formulas
without equality (`urinterpolate`: the Herbrand instances of $p and q$ that
Davis–Putnam needs, pruned by `dp_refine`, split into their $p$ and $q$
parts); universal formulas (`uinterpolate`: the topmost terms of the
relation interpolant with a function symbol of one side only become
variables, existential for $p$'s, universal for $q$'s, largest first);
arbitrary formulas (`cinterpolate` Skolemises $p and q$; `interpolate`
first replaces the common free variables by new constants `c_n`); with
equality (`einterpolate` adds the equality axioms of each side).

*OCaml and Elpi.* Where Harrison names, Elpi binds:
- the universal prefix of $p and q$ is a closure (`under`, `fol.elpi`): a
  ground instance is the closure applied to a tuple, as in `herbrand.elpi`;
  Harrison's `dp_loop` and `dp_refine` (in `herbrand.ml`, not needed by the
  earlier port, which only counts instances) are written here and return
  the tuples;
- the Skolem functions of `cinterpolate` are eigenvariables of `pi`, alive
  only inside the continuation of `skolem`. The interpolant is returned
  from inside that scope, so Elpi itself checks that it mentions none of
  them (an interpolant that did could not be bound to the output variable,
  created outside). A first version unified the Skolem form with `P1 && Q1`,
  variables created outside the scope: the unification failed, for this
  very reason; the variables are now those of a clause called inside;
- the variables `v_1`, `v_2`, ... of `uinterpolate` are binders, and a term
  is abstracted by a local rule for `copy`:
  ```
  abstract-term Fp (fn F As) C (Q D) :-
    (pi x\ copy (fn F As) x =!=> copyf C (D x)),
    std.length As N, if (mem (pr F N) Fp) (Q = ex) (Q = all).
  ```
- the terms to abstract are sorted by decreasing size with Harrison's
  merge sort, whose order of equal elements decides the order of the
  quantifiers (`hsort`, moved from `real.elpi` to `lib.elpi`); his
  `subtract`, which makes sets of its arguments, is in `lib.elpi` too.

*Tests* (`tests/interpolation-examples.elpi`): the 10 examples of
`interpolation.ml`, each interpolant checked as in the book (MESON proves
$p => c$ and $q => not c$, with the same depths as Harrison's MESON; the
propositional one by `tautology`), plus a direct test of `pinterpolate`.
Eight results are identical to OCaml's. `interpolate 1` is the same up to
the order of two conjuncts. `test_interp 1` differs: Elpi finds
$exists v_1. forall v_2. ...$ where OCaml finds
$forall v_2. exists v_1. ...$ (both are interpolants: MESON proves both
implications with the same depths). The reason is the names of the Skolem
constants: Harrison's `c_y` (of $p$) comes after `c_x` (of $q$), so his
Herbrand universe lists `c_x` first; ours are eigenvariables ordered by
creation, `p`'s first. Checked: Harrison's code with `c_y` renamed `c_a`
gives our result. Times: under 0.3 s for each example in Elpi.

= Combining decision procedures: Nelson–Oppen

*What it computes* (`combining.ml`). Validity in a combination of theories
with disjoint signatures: linear integer or real arithmetic and
uninterpreted functions (congruence closure). Each disjunct of the DNF of
the negation is homogenised (a subterm of another language becomes a new
variable `v_n` with its definition $v_n = t$), its literals are split by
language, and the equalities between the shared variables are propagated:
the naive version refutes every arrangement (partition) of the shared
variables; the final one looks for a smallest disjunction of equations that
some procedure proves, then refutes each case with the equation added
(`nelop_refute`, with `findsubset`).

*OCaml and Elpi.* A language is a triple of functions in OCaml; here a
constant (`int-lang`, `real-lang`, `uninterpreted Ls` for the symbols the
languages `Ls` leave) with rules `lang-fn`, `lang-pr` and `lang-dp`, the
last calling `integer-qelim` (`cooper.elpi`), `real-qelim` (`real.elpi`) or
`ccvalid` (`cong.elpi`). Harrison's continuation-passing homogenisation
(`listify`, `homot`, `homol`, `homo`) is relational code threading the
counter and the definitions: the same variable numbers and definitions
(on the running example, the book's `v_1`, `v_2`, `v_3`). His searches with
exceptions are backtracking cut at the first answer: `find` in `chooselang`
is `std.mem Ls L, lang-fn L S, !`, and `findsubset` is
```
findsubset L P S :- std.length L N, between 0 N M, subset-of-size M L S, P S, !.
```
with `subset-of-size` giving the subsets of size `M` in the order of
Harrison's `findasubset`. `predicates` comes from `decidable.elpi` (through
`cooper.elpi`): `equal.elpi` defines it too, and Elpi refuses the two
together (overlapping rules of a function), so it is not accumulated.

`allpartitions` (the arrangements of the naive version; Bell numbers)
first used `std.fold-right`: 20 s for the 21 147 partitions of 9 elements.
The last step of `std.fold` and `std.fold-right` binds the output to the
accumulator, and the occurs check of that binding walks the whole
accumulator, at each of the many calls: quadratic. Harrison's
`itlist f l acc` is now a loop over the reversed list with the accumulator
as an input, in `:nooc` predicates: 0.35 s for 9 elements; with Harrison's
`subtract` (a `setify` of the classes at each insertion, by the generic
`compare`), 10 s for the 115 975 partitions of 10 elements.

*Tests* (`tests/combining-examples.elpi`): the 25 examples of
`combining.ml` (the two checks of the running example, the naive procedure,
the Bell numbers 1 to 10, the 15 problems of `nelop`, the six
non-convexity examples of real and integer quantifier elimination); all
answers identical to OCaml's (two are not proved, in both: they need
arrays, and lists). Times: under 0.4 s for each problem in Elpi; the Bell
numbers 12 s.

= An LCF kernel

*What it computes* (`lcf.ml`). The kernel of chapter 6: theorems of a
Hilbert system for first-order logic with equality (Tarski's trick: no
substitution rule), with two rules (modus ponens, generalisation) and 19
axiom schemas, the defined connectives given by equivalences.

*What "LCF-style" means here.* In OCaml `thm` is an abstract type: only the
functions of the module `Proven` make theorems, so every theorem comes
from the rules. Elpi has no abstract types; the kernel uses three of
Elpi's own means instead, and the guarantee is the following.

+ The theorem constructor is a fresh constant made by `pi`, not a declared
  one: `lcf G` adds the rules of the kernel as local rules (`==>`) that
  mention it, then runs `G`.
  ```
  lcf G :- pi mk\ [
    (pi P Q P1\ modusponens (mk (P --> Q)) (mk P1) (mk Q) :- P1 == P, !),
    (pi X P G\ gen X (mk P) (mk G) :- quantify X P G, !),
    (pi P Q\ axiom-addimp P Q (mk (P --> (Q --> P))) :- ground [P, Q], !),
    ...
    (pi P\ concl (mk P) P :- !)
  ] ==> G.
  ```
  No source text can name `mk`, and outside `lcf` the rules do not exist.
  A theorem cannot leave `G` either: a variable made outside `lcf` cannot
  be bound to a term containing `mk` (Elpi's scope check), so the code of
  a proof is a predicate called inside `lcf`, and only formulas (the
  conclusions) come out.
+ The theorem arguments of the rules are inputs (signatures with `->`):
  Elpi matches them and never instantiates the caller's terms, so a
  variable passed for a theorem makes the rule fail instead of becoming a
  theorem.
+ The formulas and terms given to the axioms must be ground, so a theorem
  cannot change after it is made.

What is not guaranteed: Elpi's reflective builtins take any term apart.
`name Th Mk [_]` gives the constructor of a theorem, and
`name Th' Mk [bot]` makes a "theorem" of false (a test shows it), as
`Obj.magic` would in OCaml. Code that does not apply them to theorems
makes theorems only by the rules; nothing checks that a file does not.

*Binders.* Formulas use Elpi binders, so the kernel works up to
alpha-conversion: modus ponens compares with `==`, which identifies
alpha-equivalent formulas (HOL Light's kernel does the same with its own
test). The axioms with a quantifier take the body as a function:
`axiom-allimp (x\ P x) (x\ Q x)` is
$(forall x. p ==> q) ==> (forall x. p) ==> (forall x. q)$. Harrison's side
conditions on variable names then hold by construction: in
$p ==> forall x. p$ the binder does not occur in $p$, in
$exists x. x = t$ it does not occur in $t$. Only `gen` takes a name: it
binds the free variable `fvar X` of a theorem.

*Tests* (`tests/lcf-examples.elpi`; `lcf.ml` has no examples): each rule on
the instance written in Harrison's comment, and what the kernel refuses:
modus ponens with an antecedent that does not match, a variable for a
theorem, an unknown in an axiom, a rule called outside `lcf`, a theorem
bound to a variable made outside `lcf`; and one test that the loophole
above is there (25 examples). The test helpers (`tests/lcf-check.elpi`)
run each proof inside `lcf` and compare the conclusion with Harrison's
(parsed: equal up to the names of bound variables).

= Propositional derived rules

*What it computes* (`lcfprop.ml`). About 40 derived rules (`imp_refl`,
`imp_trans`, `imp_swap`, `and_pair`, `contrapos`, ...), each a function
from theorems to a theorem calling only the kernel and earlier rules, and a
tableau prover that produces proofs (`lcfptab`, `lcftaut`).

*OCaml and Elpi.* The same functions, as Elpi functions (`func`) whose
destructors (`dest_imp`, `antecedent`, ...) are patterns: a theorem of the
wrong form makes the rule fail, where OCaml raises an exception. The
nested applications are written with `{...}`, as in
```
imp-swap Th R :- dest-imp Th P (Q --> S),
  imp-trans {axiom-addimp Q P} {modusponens {axiom-distribimp P Q S} Th} R.
```
`itlist` is `std.fold-right`. `lcfptab` keeps Harrison's order of cases,
with a cut after each test.

*Tests* (`tests/lcfprop-examples.elpi`): the three `lcftaut` examples;
theorems identical to OCaml's (the 17 propositional problems of
`lcffol.ml` are run with `lcffol.elpi`). Times: 0.2 s at most in Elpi.

= First-order derived rules

*What it computes* (`folderived.ml`). Equality (`eq_sym`, `eq_trans`,
`icongruence`), quantifier rules (`gen_right`, `genimp`, `exists_left`),
and the substitution rules that Tarski's trick replaces: `subspec`,
`subalpha`, `isubst` ($s = t ==> p[s] ==> p[t]$), `alpha` (renaming a bound
variable), `ispec` ($(forall x. p[x]) ==> p[t]$) and `spec`.

*OCaml and Elpi.* The rules that take a variable name take it as in OCaml:
the free variable `fvar X` of a theorem, bound by `gen`; the bodies given to
the kernel's quantifier axioms are made by abstracting it
(`abstract X F B :- (pi x\ bind-fvar X x F (B x)), !`). The rules that go
under a quantifier of a formula (`isubst`, `alpha`, `ispec`) open its binder
with a new free variable, a `variant` of `x` free nowhere. Harrison renames
a bound variable only when it clashes (the second branch of the `Forall`
case of `isubst`, the `alpha` step of `ispec`, the source of the bug his
comment says is fixed); a binder never clashes, so these become the plain
case:
```
isubst S T (all P) (all Q) Th :- !, fresh-var [all P, all Q] [S, T] X,
  P1 = P (fvar X), Q1 = Q (fvar X),
  imp-trans {gen-right X {isubst S T P1 Q1}} {axiom-allimp P Q} Th.
ispec T (all P) Th :- fresh-var [all P] [T] X,
  subspec {isubst (fvar X) T (P (fvar X)) (P T)} Th.
```
The theorems are the same up to the names of bound variables, which the
kernel identifies. (Where Harrison's first branch needs its bound variable
not free in $s$ or $t$ and fails otherwise, this version succeeds.)

*Tests* (`tests/folderived-examples.elpi`): the 16 examples of
`folderived.ml` (one more line of the file, `isubst` with three arguments,
is a partial application that only prints a function); theorems identical
to OCaml's up to bound variable names. Times: 0.03 s at most in Elpi.

= A first-order prover producing proofs

*What it computes* (`lcffol.ml`). A tableau prover, as in `tableaux.ml`,
whose refutation is turned into a theorem of the kernel: `lcffol` proves
$p$ from a refutation of $not forall dots. p$. Instead of Skolemising
first, the tableau introduces a Skolem term $f(dots)$ when it meets
$not forall y. p$ and records the hypothesis
$p[f(dots)] ==> forall y. p$; at the end the Skolem terms are replaced by
variables and the hypotheses eliminated (`elim_skolemvar`, the
deskolemisation of section 6.7).

*OCaml and Elpi.* Harrison's `lcftab` is written in continuation-passing
style: the continuation runs the other branches, and builds the proof, a
function of the final instantiation; `tryfind` and exceptions backtrack over
the literals that close a branch. In Elpi:
- the search is direct and Elpi backtracks: closing with a literal of the
  branch (in order) or, failing that, extending the branch, is a
  disjunction;
- the formulas hold the variables $X_k$ of the instances as free
  variables, as in OCaml, so the syntactic tests (`p = q`, matching a
  formula against the table of Skolem functions) are Harrison's; his
  environment `env` is one Elpi unknown per $X_k$ (the state keeps the
  pairs), and unifying two complementary literals is Elpi's unification of
  their instances, with the occurs check, undone by backtracking;
- the continuation becomes a proof term, one constructor per closure rule
  of Harrison (`add_assum'`, `imp_false_rule'`, ...): once the search
  succeeds the term is replayed into kernel inferences (`replay`), through
  the instantiation and the map from Skolem terms to variables $Y_i$.
```
lcftab Sl [P|Fl] Lits N St Pr St1 :- literal P, !, St = st _ _ Xs,
  ( nth-mem Lits 0 P' I, inst Xs P A, inst Xs P' B, complementary A B,
    Pr = complits [P|Fl] Lits I, St1 = St
  ; lcftab Sl Fl [P|Lits] N St Pr0 St1, Pr = front {std.length Fl} Pr0 ).
```
The search is in the same order as Harrison's, and the search depths found
are his on all the examples. The table of Skolem functions opens each
binder with a free variable named after its depth, where Harrison keeps the
user's names: two subformulas equal up to the names of their variables give
one Skolem function where OCaml gives two, which match the same formulas
(only the names $f_i$ differ).

One step is computed differently: where Harrison proves
`eliminate_connective fm` during the search only to read the consequent of
the theorem, the search reads it from the definitions (`eliminated`); the
replay proves it. Same formula; the search is 2.5 times faster on p38.

Two Elpi traps met here: in a clause body, `_` inside a term is a discarded
variable, not a new unknown shared with the term's later uses (the state
holds `U_`, a named fresh variable); and the pattern `(T as X)` is not
OCaml's alias in a clause head.

*Tests* (`tests/lcffol-examples.elpi`): all the examples of `lcffol.ml` (p58
and ewd1062_1 in the text; p1-p17 by `lcftaut`; p1-p60 by `lcffol`, without
p34, p43 and p45, commented out there; gilmore_3-9, davis_putnam_example,
ewd1062_1-2): each theorem has the input as conclusion, and the depth found
is Harrison's (`tools/ocaml/lcffol.ml`), 76/76. On p55 the number of
calls of `lcftab` is OCaml's at each depth (counted at depths 5 to 7), so the
search is the same; each call costs about 20 times OCaml's. The 76 examples
take 154 s in Elpi, against 25 s for the OCaml driver; the longest are p55
(53 s; OCaml 3.1 s), gilmore_9 (27 s; 3.1 s), gilmore_8 (20 s; 2.6 s),
davis_putnam_example (15 s; 2.2 s), gilmore_4 (13 s; 1.5 s) and p38 (7.6 s;
1.2 s). Most of the time of a found proof goes into its replay: on p38,
0.5 s of search and 6 s of kernel inferences (784 proof steps).

Pinned timings (`tools/bench.sh 3 lcf`, one E-core, medians of 3, time of
one run of the procedure): `lcftaut` p12 0.26 s against 0.016 s (16
times); `lcffol` p38 8.9 s against 1.25 s (7 times), p55 69 s against 4.3 s
(16 times), gilmore_9 28 s against 4.0 s (7 times).

= Goals, tactics and Mizar-style proofs

*What it computes* (`tactics.ml`). A goal state holds goals (labelled
hypotheses and a conclusion) and a justification, the function from the
theorems of the goals to the theorem of the whole. Tactics (`conj_intro_tac`,
`imp_intro_tac`, `auto_tac`, ...) and, on top of them, a declarative proof
language in the style of Mizar: `assume`, `fix`, `note`, `have`, `so`,
`consider`, `take`, `cases`, `conclude`, `our thesis`, `qed`, with
justifications `by`, `using`, `at once` and nested `proof`s; the steps not
justified by the theorems given are proved by `lcffol`.

*OCaml and Elpi.* The justification is a predicate value built by partial
application, as Harrison's closures are; tactics are predicates
`goals -> goals` and a proof is a list of them, so the proofs read as in the
book:
```
prove {f "(forall x y. x <= y <=> x * y = x) /\ ... ==> ..."} [
  ...
  fix "x", fix "y",
  assume [pr "xy" {f "x <= y"}],
  so have {f "x * y = x"} by ["le"],
  ...
  so conclude {f "f(x) <= f(y)"} by ["le"],
  qed]
```
(`f` parses a formula, `t` a term; Harrison's `at once` is the predicate
`at` with the constant `once`, his `our thesis` the predicate `our` with
the constant `thesis`.) The tactics are `pred`, not `func`: Elpi's
determinacy checker does not follow functions stored in data. The tactics
that introduce a variable (`fix`, `consider`) take its name; the change of
bound variable in `gen_right_alpha` is the identity up to alpha. The
interactive commands `g`, `e`, `es`, `b` keep the current goal in a global
reference; Elpi has no global mutable state, and they are not ported.

*Tests* (`tests/tactics-examples.elpi`): the 15 proofs of `tactics.ml` (the
goal-by-goal example `g0`...`g3`, the packaged proof, ewd954, the 12 further
examples, including Harrison's alternative `lemma` construct); each gives a
theorem whose conclusion is the goal, as in OCaml
(`tools/ocaml/tactics.ml`). 5.0 s in Elpi, against 0.6 s in OCaml; the
three proofs with the axioms of ewd1062 take 1.3 s each (OCaml 0.15 to
0.19 s), the others at most 0.2 s (OCaml 0.015 s).

= Limitations: Gödel's theorems

*What it computes* (`limitations.ml`, chapter 7). Gödel numbering of terms
and formulas; diagonalisation (on strings, then on formulas); a decider for
$Delta$-sentences of arithmetic (`dholds`) and the $Sigma$/$Pi$ classification;
the verification of true $Sigma_1$ sentences (`veref`, `sholds`,
`sigma_bound`); Turing machines (`exec`); Robinson arithmetic with LCF
proofs: evaluation of ground terms (`robeval`), the consequences of the
axioms (`robinson_thm`, a declarative proof with `tactics.elpi`),
(dis)proof of ground equations (`rob_eq`, `rob_ne`) and a prover for true
$Sigma_1$ sentences (`sigma_prove`); finally the essence of Gödel's first
theorem (by `meson`) and Löb-style second theorem (a declarative proof).

*OCaml and Elpi.*
- Gödel numbers are big (34 digits for $not(x = 0)$): a small module `nat`
  (lists of base-10000 digits) gives the sums and products that
  `number`, `pair`, `gterm` and `gform` need, where OCaml uses `Num`. The
  evaluators (`dtermval`, `dholds`, `veref`) use Elpi integers with the
  checked operations of `num.elpi`.
- HOAS keeps no names of bound variables: `gform` of a quantified formula
  numbers the formula whose binders are named `x1`, `x2`, ... after their
  depth (the printer's names). The examples of the book have no quantifier;
  in general the numbers differ from Harrison's, which depend on the names
  written, and alpha-equivalent formulas get the same number.
- The evaluators open a binder with an eigenvariable (`pi x\`) and extend
  the valuation with it; Harrison's side condition of a bounded quantifier
  (the bound does not contain the variable) is the pattern
  `all x\ atom A [x, T] --> P x` itself, which only matches a `T` without
  `x`.
- Harrison's `sign` function in `veref` (the identity, or composed with
  negation) is a boolean flag.
- A Turing machine's tape is a list of bindings, newest first, as
  Harrison's finite partial functions `(r |-> s) f`.
- Theorems cannot leave `lcf`, so Harrison's top-level theorems (the
  axioms `suc_inj` ... `lt_def`, and the consequences `suc_0_l` ... `lt_0`
  of `robinson_thm`) are local rules `rob Name Th`, set up once by
  `with-robinson-axioms` and `with-robinson` inside `lcf`: a small theory
  of named lemmas, which the procedures look up.

Two Elpi traps met here, as in `lcffol.elpi`: a function called with its
output given skips a clause whose head output is a different constant and
goes on to the next clause, so the loops over a range (`exists-range`)
never stopped when called with `tt`; outputs are now never constants in
clause heads. And `{f X} = {f Y}` is needed where `f X = f Y` unifies the
two terms instead of comparing values.

*Tests* (`tests/limitations-examples.elpi`): all the examples of
`limitations.ml`; results identical to OCaml's (`tools/ocaml/limitations.ml`,
built with the code of `limitations.ml` in front by `tools/ocaml-lim.sh`:
`robinson_thm` is a top-level proof, which would otherwise run at the
start of every OCaml driver), 19/19. 22 s in Elpi against about 3 s in
OCaml: `robinson_thm` 10 s (OCaml 1.7 s), the second theorem 8.1 s (1.0 s),
`sigma_prove` 0.8 s (0.07 s).

The book's essence of the first theorem is a `meson` call (found at depth
5 by both), the quine of Martin Jambon is OCaml-specific and not ported.

= Third-pass cleaning

*Shared pieces moved to the file of their level.* Closures (`inst`,
`under`, `instance`, `fresh-instance`, `under-inst`) were in
`herbrand.elpi` but are used by the tableaux, resolution and MESON too;
they are now at the end of `fol.elpi`. Iterative deepening and the unary
numbers (`deepen`, `nat`) were in `tableaux.elpi`, used by MESON: now in
`lib.elpi`. `complementary` (two literals unifying as complements) joined
`negate` in `prop.elpi`; `consistent-union`, used by Gilmore only, went
from `prop.elpi` to `herbrand.elpi`. MESON's `rules` clashed with the
`rules` of `rewrite.elpi`, so the two files could not be loaded together:
it is now `contra-rules` (and its `count`, `inst-length`). The tests of
resolution and MESON no longer load the Davis–Putnam, Herbrand and tableaux
files, and one driver, `tools/bench.elpi`, loads everything.

*Leftovers removed.* `lib.elpi` kept six set operations that nothing uses
any more (`subtract`, `intersect`, `subset`, `psubset`, `insert` and the
helpers `mem-of`, `not-mem-of`); they are gone.

*One predicate per method.* The Herbrand procedures were selected by a
string, `herbrand "gilmore" F N`, through two clauses of `herbrand.run`
indexed on it; Gilmore's step was a lambda continuation. Now:
```
% before
herbrand Method F N :- skolemize (neg {generalize F}) (g\ herbrand.run Method g N).
herbrand.run "gilmore" G N :- herbfuns G Cs Fs, under G simpdnf Cl,
  herbloop (i\ s\ k\ k {gilmore.add i s}) (s\ not (s = [])) [[]] Cl Cs Fs 0 [] 0 N.
gilmore F N :- herbrand "gilmore" F N, !.
% after
gilmore F N :- skolemize (neg {generalize F}) (g\ gilmore.run g N), !.
gilmore.run G N :- herbfuns G Cs Fs, under G simpdnf Cl,
  herbloop gilmore.next (s\ not (s = [])) [[]] Cl Cs Fs 0 [] 0 N.
gilmore.next I S K :- K {gilmore.add I S}.
```
In the same way MESON's `contra-rules` maps the partial application
`close-contra Ps` instead of the lambda `(i\ r\ close-contra Ps i r)`, which
copied the closure `Ps` at each contrapositive (lib.elpi's rule).

= Fifth pass: occurs check and goal counts

*The binding walk is the occurs check.* Binding a unification variable
checks that it does not occur in the bound term (Elpi's `move` with
`Check`); with the predicate attribute `:nooc` (Elpi 3.4.3 and later) the
output is bound without the walk: rebuilding a list of 100 elements of 200
numbers costs 86 µs instead of 4 070 (Elpi costs). The occurs check is
what makes first-order unification sound, so `:nooc` is used only on
predicates whose outputs are fresh and bound to input data (each one says
so in a comment), never on those that unify the terms of a procedure. A
new test checks that resolution does not refute `(forall x. P(x, f(x)))
==> exists y. P(y, y)`: the two clauses do not resolve, the given-clause
loop now fails when no clause is left (it looped; OCaml fails with "No
proof found"). The unification tests already check `f(x,g(y)) = f(y,x)`.

- *Sets* (`lib.elpi`). `setify` is a bottom-up merge sort (pairs, then
  unions two by two): the former split in halves called `std.length` and
  `std.split-at`, an `is` per element (about six calls each). With
  `:nooc` on `union` and `setify`: 12 clauses of `resolution p34` sorted in
  73 µs instead of 176. `simplify-sets` uses a `:nooc` `filter` and tests
  the subsets with one predicate instead of `std.exists` and two wrappers.
  `solutions` reads the answers with a `:nooc` predicate instead of a
  lambda with `=` (which always checks). Alternated runs (median of 5):
  `resolution p34` 0.136 → 0.114 s, `gilmore p45` 0.31 → 0.23 s.
- *MESON*. Each contrapositive carries the number of its assumptions
  (`contra Concl Asms K`) instead of `std.length` at each use (one `is` per
  assumption), and the halves of a goal list are cut by a `:nooc`
  `split-at`. Alternated runs against the start of the pass (median of 5):
  `meson p42` 0.115 → 0.059 s, `p43` 0.079 → 0.047 s; passing the goal
  counts down `mexpands` as well gave nothing measurable and was dropped.
- *Resolution p34: same work, slower steps.* Counters added to
  Harrison's code (`tools/ocaml/rescount.ml`) and to the Elpi code give the same search on p34: 32
  refutations, 192 input clauses, 126 given clauses, 1 010 (OCaml) and
  1 026 (Elpi) pairs of clauses resolved, 406 and 409 resolvents, 350 and
  353 incorporations (the small differences come from the set of support
  bookkeeping). The ratio is a cost per operation: OCaml spends 1.9 ms in
  the clause conversion and 4.6 ms in the loops, Elpi about 31 and 58 ms.
  Per disjunct (one example, µs, loops of 500): `pnf` 164, `psimplify`
  49, the CNF clauses as solutions of `clause` 128, `setify` 43,
  `simplify-sets` 220, closing the clauses 151, against 60 µs for the
  whole conversion in OCaml.
- *Clauses closed by distributing the closure.* The CNF is computed under
  the binders of the prefix (a closure of a list of clauses); each clause
  was then instantiated by unknowns, its unknowns collected and abstracted
  again (`close`, 25 µs per clause). `distribute` (`fol.elpi`) turns the
  closure of the list into the list of closures directly, dropping the
  binders that a clause does not use (pattern `_\ I`); the binders are in
  prefix order instead of order of occurrence, which only renames the
  rigid constants. Same counts as above; `resolution p34` 0.126 → 0.096 s
  (alternated, against the start of the pass).
- *DNF and CNF sets computed, not collected* (see Propositional logic):
  205 → 133 µs for one CNF of p34 (alternated in one process).
- *Subsumption among sets by indexing* (`simplify-sets`): each set is a
  hypothesis `starts-with L D` indexed on its first literal, so that for a
  set D only the sets starting with a literal of D are tested, instead of
  all the n#super[2] pairs: 220 → 140 µs for the 12 clauses of one
  disjunct of p34 (alternated in one process); `gilmore p45` 0.26 → 0.23
  s. Declaring the formula transformations (`psimplify`, `nnf`, `prenex`,
  ...) `:nooc` gave no measurable gain; they keep the check.
- *Parser without the check* (`formulas.elpi`). Binding a variable with
  the check copies the bound list one stack frame per element. The lexer
  binds the rest of the characters this way, and the parser binds the rest
  of the tokens. So `polytest 7` (2 133 characters, 779 tokens) overflowed
  the stack of the browser (demo page). `lex.run` and the parsing
  predicates are `:nooc`: they bind only fresh outputs, to suffixes of the
  ground input and to terms built from it. `polytest 7` now runs in
  the browser.

= Sixth pass: representation

The fifth pass found no single operation that dominates; this pass changes
how the data is held and passed. Each change keeps the search: the given
clauses of resolution (printed as rigid clauses at each step, on the eleven
resolution tests) are the same before and after, up to the numbers of the
clauses.

- *Spilled calls inside a branch.* Elpi compiles a spilled call `{f X}`
  that occurs inside a nested goal (a branch of `if`, a disjunction, the
  right of `=>`) to `sigma Y\ f X Y, ...`, and running `sigma` copies its
  body, with the data that the clause variables in it are bound to:
  `tools/costs.elpi` measures 113 µs for a spill in an `if` branch with a
  list of 1 000 numbers in scope, 1 µs with a clause variable instead. This was the
  unexplained cost of completion (Fifth pass, Elpi costs): `std.append Cs
  {std.flatten Pss} Cs1` in the else branch copied the pending pairs `Cs`
  and the rules at each new rule. Resolution had two such spills, both
  copying the used and queued clauses at each given-clause step
  (`{std.rev News}`) or each kept clause (`{subsumed-by Cl}`); they are now
  plain clause variables.
- *Clauses as program clauses* (resolution). A clause `N` is the hypothesis
  `pi x1 ... xn\ lits N [L1, ..., Lk]`; a resolution step asks `lits N L`,
  and Elpi renames the clause in one copy, where applying the closure
  copied the body once per binder (on p34, 2 052 instances: 6.5 → 3.8 ms,
  in place). The used list and the given clause are clause numbers. The
  resolvent is made rigid in one walk numbering its unknowns as it meets
  them (`rigidify-literals`), instead of collecting them, reversing the
  list and binding them. With the spills above: `resolution p46` 0.65 →
  0.44 s, p34 unchanged (95 against 98 ms) (in one process, median of 5
  alternated rounds, load 6).
- *Kept clauses built from the rigid form* (resolution). A kept resolvent
  was closed (its rigid variables collected, the list reversed, one binder
  per variable), and its two program clauses were then built from the
  closure, each walk applying the closure once per binder. The subsumer
  and `lits` clauses are now built together from the rigid clause in one
  substitution walk (`rigid-rules`), the instance for backward subsumption
  is a call of the new `lits` clause, and backward subsumption first asks
  whether any clause is subsumed (one call, usually failing) before
  collecting them with a `findall`. Timed in place on p34 (353
  incorporations, 20 repetitions each), building the clause took 27 µs and
  the `findall` of backward subsumption 29 µs, against 14 µs for the
  failing call. Whole runs: p34 0.108 → 0.104 s, p46 0.64 → 0.58 s (7
  alternated rounds, load 9.5 to 10, so near noise); the code lost the
  closing of rigid clauses (`close-rigid` and three helpers).
- *Clause conversion, per disjunct of p34* (in place, 1 000 repetitions,
  load 9 to 10, µs): `pnf` 167 (`psimplify` 46, `nnf.raw` 22, the rest
  `prenex`), `nnf` again inside `simpcnf` 61, `cnf-sets` 51, `setify` 103,
  `simplify-sets` 226, of which 80 to drop the trivial sets: `trivial`
  enumerated the literals with `std.mem Lits (neg A)` (each try a
  unification and a choice point); it now matches the negative literals in
  a clause head (`trivial.in`), and the subset search walks the literals of
  the set the same way instead of `std.mem`. `simplify-sets` 226 → 130
  (non-trivial filter 80 → 45); `resolution p34` 0.105 → 0.096 s (7
  alternated rounds, load 8), `gilmore p45` unchanged (0.283 against
  0.287 s). The indexing of `starts-with` (discrimination tree, or
  first-argument indexing at depth 1, 2 or 3) changes nothing.
- *No second NNF.* `simpcnf` computes the NNF of its argument, as
  Harrison's does; resolution, MESON and Davis–Putnam call it on the
  matrix of a prenex form, which is already simplified and in NNF, so
  `nnf` gave it back unchanged (61 µs per disjunct of p34). They call
  `simpcnf.nnf`, the same without `nnf`. With the change above:
  `resolution p34` 0.111 → 0.096 s (7 alternated rounds, load 8.5).
- *Completion: the pending list and the critical pairs.* Timed in place
  (one run of `complete`, group theory): orienting the 1 606 pending pairs
  233 ms (rewriting 212 ms), the critical pairs of the 29 new rules 186 ms,
  and `std.flatten [Cs|Pss]` 49 ms: rebuilding the pending list at each
  new rule bound each of its equations with the occurs check. `flatten`
  and `append` without occurs check (`lib.elpi`, outputs fresh and bound
  to input elements) replace it, and the critical pairs are the solutions
  of a named predicate `crit1.one E1 E2` instead of a lambda with seven
  `sigma`, each copying the body and the equations it holds. In one
  process, median of 5 alternated rounds, load 5: `complete` 435 → 346 ms
  (flatten alone 434 → 396), `complete_and_simplify` 428 → 365 ms. Taking
  the spill out of `lpo-gt` (`heavier F {std.length As} ...` in a
  disjunction) gave nothing measurable (493 against 444 ms) and was not
  kept.
- *Davis–Putnam and DPLL: lists of clauses per literal.* "The clauses
  containing `L`" was a `findall (in-clause L C_)` over one hypothesis per
  clause and literal: two per `assume` (the clauses to take out, the
  clauses to propagate), one per pure literal, at about 10 to 20 µs each
  (322 `findall` in `dplltaut (prime 11)`). Each literal now has one
  current hypothesis `with L Cs`, the clauses containing it, the last added
  first as the `findall` gave them; recording a clause adds, for each of
  its literals, the list with the clause in front, which shadows the
  previous one. The sides of a Davis–Putnam resolution step are read from
  the same lists without `findall`. `unions` (definitional CNF) flattens
  without occurs check. Same results on the tests; 7 alternated rounds
  (5 for the last three), load 7 to 10: `davisputnam p36` 0.21 → 0.12 s,
  `davisputnam p29` 3.64 → 3.17 s, `dplltaut (ramsey 3 3 6)` 44 → 24 ms,
  `dplltaut (prime 11)` 42 → 36 ms. The final runs showed the cost for
  Davis–Putnam proper (`dptaut`, the resolution strategy): `dptaut
  (ramsey 3 3 6)` 0.72 → 1.11 s, because each of its many resolvents
  copied, when assumed, the lists of its literals, which grow with every
  resolvent. Resolvents are now recorded as one hypothesis `added L C`
  per literal, as before the change, read by a `findall` only once a
  resolution step has assumed `grown`; the loaded clauses keep the lists.
  Against the code before the change (5 alternated rounds, load 6.5):
  `dptaut (ramsey 3 3 6)` 0.73 → 0.81 s and `dptaut (prime 11)` 0.142 →
  0.176 s (a loss left: the base list read besides the `findall`),
  `davisputnam p36` 0.168 → 0.110 s, `dplltaut (ramsey 3 3 6)` 46 → 36 ms.
- *Tried and dropped* (same searches, measured with `tools/bench.sh`'s
  method, 5 to 7 alternated rounds): resolution candidates by indexing
  (each literal of a used clause a program clause `clit L N`, one query
  per literal of the given clause, the candidates as hypotheses, so that
  only they are tried; on p34 only 275 of the 1 026 pairs give a
  resolvent): p34 0.100 → 0.129 s, p46 0.49 → 0.55 s, the `findall` and
  hypotheses of each step cost more than the pairs they spare; tableaux
  indexed on the first formula of the list (`:index (2)`, one predicate
  instead of `expand` and `expand-next`): `tab p45` 0.167 → 0.263 s; the
  literal clauses of `expand` calling `expand` directly (two clauses each
  instead of `expand-next`): 0.153 against 0.177 s; the spill out of the
  second branch of DPLL's case split (`{opposite P}`, the table in
  scope): `dplltaut (prime 11)` 41 against 51 ms, `davisputnam p36` 169
  against 165 ms, noise.

= Seventh pass: speed

Goal: each procedure within 2 times of Harrison's compiled OCaml. Method:
profile first (copies of the code with `gettimeofday` around the parts and
counts of calls printed, Elpi's trace being too slow on these runs), then
change, then measure as `tools/bench.sh` does, with the old Elpi code (start
of this pass, commit `7c36980`) run in the same rounds: OCaml, new and old
alternated, 5 rounds, pinned on one idle efficiency core, load under 4.
Every change keeps the test logs identical (all 571 examples, timing lines
aside).

*What was found and changed.*

- *Numerals* (`num.elpi`). The chapter 5 claim of about 15 µs per numeral
  operation was right for reading: reading `"3"` cost about 15 µs more than
  an empty loop, `"-12/7"` 80 µs, a non-numeral 10 µs (a regular expression
  match, about 14 µs, before any conversion), and `num.add` 8.5 µs (an
  overflow test through a `small` predicate). Now the first character and
  the length decide (the regular expression only for longer strings), the
  overflow tests are sign tests after the operation, and `"0"`, the
  constant coefficient of most canonical polynomials, is read by a clause of
  its own: about 8 µs for a read, 4.6 µs for `num.add`. Writing a numeral
  costs about 3 µs.
- *Cooper* (`cooper.elpi`, `prop.elpi`). The stamp problem builds 121 830
  atoms from 262: each costs about 70 µs in `linrep` and 31 µs in `evalc`.
  `evalc` tested the relation by a list membership: now facts. `psimplify`
  walked its whole input when binding its output (the occurs check):
  declared `:nooc`, the simplification of the final formula goes from 1.85
  to 0.44 s.
- *Complex and real* (`complex.elpi`). 66 000 additions and 37 000
  multiplications of polynomials on the quadratic: their clauses now match
  the head variable of both polynomials in the head (no helper predicate).
- *Gröbner bases* (`grobner.elpi`). Half of the time went to printing the
  progress message, which computed the length of the pair list at each
  step: the lengths are now counted. Sums, differences and maxima of
  exponent lists are recursive predicates instead of `std.map2` with `is`.
- *Decision procedure for the AE fragment* (`lib.elpi`, `formulas.elpi`).
  Of 10.6 s on the group example, 7.1 s went to `unions` of the 4 096 ground
  instances (sorting 24 576 clauses with `compare`) and 4.1 s to DPLL on
  the 7 945 clauses left. `compare` took literals and terms apart with the
  `constant` builtin: atoms, negations and function terms now have their
  own clauses, the same order (60 → 28 µs for two literals that differ at
  their last argument).
- *Stålmarck* (`stal.elpi`). On `mk_adder_test 4 2`: 147 699 wakings of
  the suspended triggers, 84 284 new suspensions, 78 839 equations. Each
  `declare_constraint` copies the list of hypotheses of the current scope
  (Elpi filters the local program into the suspended goal): 3 µs with no
  hypothesis, 17 µs under 1 000, 55 µs under 3 000. The four hypotheses per
  atom (cell, rank, number, atom of a number) are now two (one for the
  cell, rank and number together): 23.0 → 20.0 s.
- *Tried and dropped*: no occurs check in the BDD operations (the tables
  are builtin maps, no walk; 12.1 against 12.2 s for three runs); two clauses
  for the `-1` cases of `bdd-and` instead of a disjunction (1.5 %, noise);
  spills taken out of `pdivide` and of the Gröbner reduction (no change).

*Results* (procedure times in seconds, median of 5; lowest and
highest, in parentheses):

#table(
  columns: 5,
  [*Example*], [*OCaml*], [*Elpi before*], [*Elpi after*], [*ratio before → after*],
  [`aedecide` (group)], [0.90], [10.73 (10.60–11.46)], [8.10 (8.02–8.42)], [11.9 → 9.0],
  [`integer_qelim` (stamp)], [1.137], [21.71 (21.60–22.38)], [13.44 (13.31–13.74)], [19.1 → 11.8],
  [`complex_qelim` (quadratic)], [0.120], [3.68 (3.63–3.72)], [1.745 (1.740–1.750)], [30.7 → 14.5],
  [`polytest` (Lagrange 8)], [0.0149], [0.482 (0.480–0.500)], [0.282 (0.280–0.288)], [32.2 → 18.9],
  [`real_qelim` (quadratic)], [0.272], [8.46 (8.39–8.85)], [5.05 (4.97–5.07)], [31.1 → 18.6],
  [`grobner_decide` (resultant)], [0.0027], [0.682 (0.670–0.692)], [0.264 (0.260–0.266)], [254 → 98],
  [`wu` (Simson)], [0.0388], [1.140 (1.120–1.155)], [0.575 (0.565–0.580)], [29.4 → 14.8],
  [`stalmarck (prime 11)`], [0.0326], [0.379 (0.378–0.384)], [0.329 (0.325–0.353)], [11.6 → 10.1],
  [`stalmarck (mk_adder_test 4 2)`], [3.00], [22.98 (22.73–23.32)], [20.04 (19.89–20.38)], [7.7 → 6.7],
  [`stalmarck (ramsey 3 3 6)`], [3.64], [21.78 (21.55–21.93)], [19.23 (19.10–19.33)], [6.0 → 5.3],
  [`bddtaut (mk_adder_test 4 2)`], [0.363], [4.04 (4.01–4.05)], [3.99 (3.97–4.03)], [11.1 → 11.0],
  [`ebddtaut (prime 101)`], [0.104], [1.684 (1.662–1.686)], [1.534 (1.514–1.546)], [16.2 → 14.7],
  [`ebddtaut (mk_adder_test 9 5)`], [0.314], [3.24 (3.23–3.29)], [3.14 (3.12–3.20)], [10.3 → 10.0],
  [`paramodulation idempotent`], [0.010], [0.070 (0.068–0.072)], [0.072 (0.068–0.072)], [7.0 → 7.2],
  [`paramodulation ewd`], [0.002], [0.040 (0.034–0.040)], [0.044 (0.038–0.048)], [20 → 22],
  [`paramodulation cc`], [0.008], [0.074 (0.072–0.074)], [0.072 (0.070–0.076)], [9.2 → 9.0],
  [`complete group`], [0.210], [0.480 (0.475–0.495)], [0.455 (0.450–0.465)], [2.3 → 2.2],
  [`complete_and_simplify group`], [0.212], [0.545 (0.525–0.565)], [0.525 (0.495–0.525)], [2.6 → 2.5],
)

The chapter 5 rounds ran on core 9 at load 2.6, the others at load 1.6 to
2.7. Paramodulation and BDD did not change beyond the spread (their code
was not changed; paramodulation's OCaml times are at the 1 ms resolution
of the timer). After this pass, the keys of the BDD tables became strings, for the
browser (see BDDs): 19 to 32 % slower natively; and chapter 5 became exact
(see Numbers in chapter 5): the stamp problem 10 % slower.

*What keeps them above 2 times.* No single operation dominates any more;
the remaining cost is the number of Elpi goals per OCaml step, each goal
0.3 to 1.5 µs and about 570 words of allocation for one iteration of a
trivial loop.

- *BDD* (`bddtaut`): 60 523 `bdd-and` steps of about 66 µs, some 40 goals
  each (codes of pairs and nodes by `is`, finds and adds in builtin maps,
  the expansion of two nodes); OCaml does a step with two hash table
  lookups.
- *Stålmarck*: the triggers are goals suspended on the cells of the
  classes; any binding of a cell wakes all the goals suspended on it, and
  most go back to sleep (84 284 of 147 699). OCaml finds the triggers of
  the two merged classes in a table.
- *Paramodulation* (`idempotent`, `ewd`, `cc`: 0.06 to 0.1 s): about 70 µs
  per incorporated clause (unused-clause hypotheses 75 µs, subsumption tests),
  2 to 3 ms of paramodulants per given clause, no part above a third.
- *AE fragment*: sorting the ground instances (3.3 s for 24 576
  clauses, 7 945 different; a comparison of two clauses 23 to 39 µs) and
  loading the 7 945 clauses into DPLL (3.8 s, about 300 µs
  per clause for its occurrence hypotheses).
- *Chapter 5*: numerals stay decimal strings in terms (Harrison's
  representation), read and written at each operation; arithmetic on
  numbers held in the terms would change every procedure of the chapter.

*Two Elpi costs found on the way* (not used by the code, reported for
Elpi): `declare_constraint` copies the local program (above); and a
hypothesis indexed by a discrimination tree (`:index (12) "DTree"`) whose
key was built at run time is not discriminated past the first bound
variable in the key: 2 000 hypotheses `k (f [a,b,...])`, 11 elements, built
by a predicate, cost 550 to 830 µs per lookup, the same hypotheses written
in the program text 3.9 µs, and 3.9 µs again after a `std.findall` copy of
the list of hypotheses. The static clauses are not affected.

= Timings and line counts

*Method* (`tools/bench.sh`). CPU time (user + system) of processes, Elpi
and Harrison's code compiled by `ocamlopt` measured in the same run,
alternating, each figure the median of 5 rounds. For each side, `F` is a
process that only builds the problem (startup, for Elpi the parsing,
compilation and checking of the program, then the generation or parsing
of the formula) and `P` the time of one run of the procedure, `(T(R) - F)
/ R` for a process running it `R` times. "Procedure" is `P` Elpi / `P`
OCaml, "total" is `(F + P)` Elpi / `(F + P)` OCaml, the time of a run from
the command line. `F` is under 1 ms for OCaml and 0.17 to 0.26 s for Elpi
(of which, as Elpi reports it, parsing 0.035 s, compilation 0.10 s, type
checking 0.05 s and determinacy checking 0.05 s for the 2 000 lines
loaded). "Second" is the Elpi code at the start of this pass (commit
`3307054`), "third" at its end, measured with the same script on the same
day, load 4 to 7 on 14 cores; differences under about 15 % are noise.
OCaml's resolution is the set-of-support version (see Resolution): the
second pass compared with a procedure without set of support.

#table(
  columns: 6,
  [*Example*], [*OCaml* (s)], [*Elpi second*], [*Elpi third*], [*procedure*], [*total*],
  [`tautology (prime 7)`], [0.0042], [0.036], [0.0133], [3.2], [61],
  [`tautology (ramsey 3 3 6)`], [0.31], [1.22], [0.285], [0.9], [1.7],
  [`dptaut (prime 11)`], [0.051], [0.196], [0.146], [2.9], [6.2],
  [`dplltaut (prime 11)`], [0.0136], [0.070], [0.048], [3.5], [17.5],
  [`dplltaut (prime 9)` (false)], [0.0128], [—], [0.047], [3.6], [17.7],
  [`dplltaut (prime 13)`], [0.0122], [0.058], [0.048], [3.9], [24],
  [`dplltaut (prime 17)`], [0.099], [0.178], [0.149], [1.5], [3.6],
  [`dptaut (ramsey 3 3 6)`], [0.30], [0.74], [0.675], [2.3], [3.0],
  [`dplltaut (ramsey 3 3 6)`], [0.0086], [0.046], [0.045], [5.2], [34],
  [`gilmore p45`], [0.173], [0.28], [0.31], [1.8], [3.3],
  [`davisputnam p29`], [1.45], [3.55], [3.19], [2.2], [2.4],
  [`davisputnam p36`], [0.074], [0.156], [0.158], [2.1], [5.6],
  [`tab p34`], [0.081], [0.56], [0.31], [3.8], [6.9],
  [`tab p45`], [0.080], [0.35], [0.187], [2.3], [5.1],
  [`tab p55`], [0.42], [1.95], [0.86], [2.0], [2.6],
  [`resolution p34`], [0.0072], [0.154], [0.150], [21], [53],
  [`resolution p46`], [0.090], [2.79], [2.04], [23], [25],
  [`meson p38`], [0.058], [0.082], [0.067], [1.2], [4.6],
  [`meson p42`], [0.049], [0.097], [0.096], [2.0], [5.4],
  [`meson p43`], [0.077], [0.080], [0.074], [1.0], [3.7],
  [`meson p45`], [0.125], [0.104], [0.100], [0.8], [2.4],
  [`meson p46`], [0.067], [0.083], [0.073], [1.1], [4.8],
  [`complete` (group theory)], [0.154], [0.455], [0.375], [2.4], [3.6],
  [`complete_and_simplify` (group theory)], [0.152], [0.38], [0.425], [2.8], [3.9],
)

(`dplltaut (prime 9)` is false: the benchmark driver of the start of the
pass stopped at the first failure, so it has no second-pass figure.
`complete_and_simplify` did not change: 0.38 against 0.425 s is noise, as
alternated runs of the two versions of `rewrite.elpi` show.)

*Fourth pass* (resolution and tableaux only; the code at the start of the
pass, `aabd40e`, and at its end measured one after the other with
`tools/bench.sh`, median of 5, load about 8 on 14 cores; procedure times in
seconds, ratios against the OCaml of the same run):

#table(
  columns: 5,
  [*Example*], [*Elpi before*], [*Elpi after*], [*procedure*], [*total*],
  [`tab p34`], [0.37], [0.315], [5.6 → 3.9], [8.9 → 7.4],
  [`tab p45`], [0.197], [0.127], [2.6 → 1.8], [5.7 → 5.9],
  [`tab p55`], [0.82], [0.72], [1.8 → 1.6], [2.3 → 2.2],
  [`resolution p34`], [0.176], [0.108], [21.7 → 18.9], [55 → 49],
  [`resolution p46`], [2.67], [0.43], [22.2 → 3.9], [24.3 → 6.3],
)

The OCaml times move by up to 20 % between the two runs (`tab p34` 0.066
and 0.080 s, `resolution p34` 0.0081 and 0.0057 s), so the ratios are
known to about that much; the alternated runs given with each change
(Resolution, Tableaux) measure the changes better.

*Fifth pass* (all examples; `tools/bench.sh`, median of 5; "start" is the
code at `a161593` measured at 01:00 under load 6.5, "end" the code at
`85fef80` measured at 10:45 under load 10 falling to 5; procedure times of
Elpi in seconds, ratios against the OCaml of the same run, OCaml column
from the end run):

#table(
  columns: 6,
  [*Example*], [*OCaml* (s)], [*Elpi start*], [*Elpi end*], [*procedure*], [*total*],
  [`tautology prime 7`], [0.0034], [0.0117], [0.0093], [3.2 → 2.7], [53.2 → 52.0],
  [`tautology ramsey 3 3 6`], [0.2900], [0.2500], [0.2500], [0.8 → 0.9], [1.7 → 1.6],
  [`dptaut prime 11`], [0.0515], [0.1860], [0.1680], [3.5 → 3.3], [7.2 → 6.8],
  [`dplltaut prime 11`], [0.0114], [0.0530], [0.0370], [4.2 → 3.2], [24.0 → 18.2],
  [`dplltaut prime 9`], [0.0116], [0.0500], [0.0405], [4.4 → 3.5], [21.9 → 17.3],
  [`dplltaut prime 13`], [0.0116], [0.0630], [0.0460], [4.9 → 4.0], [22.9 → 23.8],
  [`dplltaut prime 17`], [0.1025], [0.1750], [0.1212], [1.6 → 1.2], [3.4 → 3.2],
  [`dptaut ramsey 3 3 6`], [0.2700], [0.7100], [0.7500], [2.9 → 2.8], [3.5 → 3.4],
  [`dplltaut ramsey 3 3 6`], [0.0110], [0.0500], [0.0500], [5.7 → 4.5], [26.1 → 27.3],
  [`gilmore p45`], [0.1967], [0.3233], [0.2800], [1.9 → 1.4], [3.5 → 2.6],
  [`davisputnam p29`], [1.5200], [3.6500], [3.7100], [2.3 → 2.4], [2.5 → 2.6],
  [`davisputnam p36`], [0.0620], [0.1800], [0.1440], [2.6 → 2.3], [5.4 → 5.2],
  [`tab p34`], [0.0688], [0.3250], [0.2700], [3.7 → 3.9], [5.9 → 6.7],
  [`tab p45`], [0.0675], [0.1733], [0.1400], [2.5 → 2.1], [5.1 → 4.9],
  [`tab p55`], [0.4200], [1.0400], [0.8400], [2.4 → 2.0], [2.9 → 2.6],
  [`resolution p34`], [0.0060], [0.1160], [0.0920], [18.4 → 15.3], [54.9 → 50.3],
  [`resolution p46`], [0.0800], [0.4000], [0.4800], [3.6 → 6.0], [5.9 → 8.8],
  [`meson p38`], [0.0580], [0.0820], [0.0570], [1.3 → 1.0], [4.1 → 4.9],
  [`meson p42`], [0.0560], [0.1010], [0.0750], [2.0 → 1.3], [6.6 → 4.6],
  [`meson p43`], [0.0850], [0.0840], [0.0470], [1.0 → 0.6], [4.0 → 2.9],
  [`meson p45`], [0.1280], [0.1150], [0.0790], [0.8 → 0.6], [2.8 → 2.3],
  [`meson p46`], [0.0670], [0.1130], [0.0770], [1.7 → 1.1], [5.6 → 5.2],
  [`complete group`], [0.1900], [0.3950], [0.4600], [2.3 → 2.4], [3.9 → 3.6],
  [`complete_and_simplify group`], [0.1980], [0.4750], [0.4500], [2.7 → 2.3], [4.1 → 3.5],
)

Under the same load the start and end codes give `resolution p46` 0.51
and 0.53 s (alternated, 9 rounds): its 6.0 comes from an OCaml reading of
0.080 s, against 0.11 to 0.13 s in the other runs. `tab p34` and
`complete` did not change in this pass (no change touches them; 3.7 → 3.9
and 2.3 → 2.4 are noise); the gains are on MESON (stored assumption
counts), Gilmore and the short DPLL runs (sets), and `resolution p34`
(clause conversion).

*Under 2 times OCaml* (procedure, fourth pass): `tautology (ramsey 3 3 6)`, `dplltaut
(prime 17)`, `gilmore p45`, `tab p55` (2.0), the five MESON problems
(p42 at 2.0). *Not under 2 times*: the short propositional runs (2.3 to
5.2), the first-order Davis–Putnam (2.1, 2.2), `tab p34` and `p45` (3.8,
2.3), completion (2.4, 2.8), resolution (21, 23). *Total* times are
above 2 times OCaml everywhere but `tautology (ramsey 3 3 6)`: the 0.2 s
of Elpi startup alone is 15 to 50 times the whole OCaml run of the short
examples.
After the fifth pass (procedure, end run above): under 2 times OCaml, the
five MESON problems (0.6 to 1.3), `gilmore p45` (1.4), `tautology
(ramsey 3 3 6)`, `dplltaut (prime 17)`, `tab p55` (2.0); not under 2
times, `tab p45` (2.1), the first-order Davis–Putnam (2.3, 2.4),
completion (2.3, 2.4), `tautology (prime 7)` and `dptaut` (2.7 to 3.3),
the short DPLL runs (3.2 to 4.5), `tab p34` (3.9), `resolution p46`
(about 4 to 6) and `resolution p34` (15).

*Sixth pass* (all examples; `tools/bench.sh`, median of 5; "start" is the
code at `dfa837d` measured at 12:20 to 12:25, "end" the code at `89bcfc7`
measured just before, 12:16 to 12:20, load 8.5 to 9.7 on 14 cores with
other jobs running; OCaml column from the end run, ratios against the OCaml
of the same run):

#table(
  columns: 6,
  [*Example*], [*OCaml* (s)], [*Elpi start*], [*Elpi end*], [*procedure*], [*total*],
  [`tautology prime 7`], [0.0037], [0.0123], [0.0103], [3.4 → 2.8], [66.4 → 57.6],
  [`tautology ramsey 3 3 6`], [0.2933], [0.3000], [0.3100], [0.9 → 1.1], [1.7 → 1.7],
  [`dptaut prime 11`], [0.0510], [0.1760], [0.1600], [3.1 → 3.1], [7.2 → 8.0],
  [`dplltaut prime 11`], [0.0122], [0.0400], [0.0300], [3.1 → 2.5], [22.7 → 18.9],
  [`dplltaut prime 9`], [0.0138], [0.0455], [0.0375], [3.4 → 2.7], [22.1 → 23.0],
  [`dplltaut prime 13`], [0.0148], [0.0460], [0.0470], [3.5 → 3.2], [16.6 → 22.1],
  [`dplltaut prime 17`], [0.1087], [0.1175], [0.1013], [1.1 → 0.9], [3.0 → 2.8],
  [`dptaut ramsey 3 3 6`], [0.2700], [0.7250], [0.9400], [2.8 → 3.5], [3.8 → 4.2],
  [`dplltaut ramsey 3 3 6`], [0.0096], [0.0430], [0.0350], [4.8 → 3.6], [27.0 → 29.7],
  [`gilmore p45`], [0.1767], [0.2967], [0.2300], [1.5 → 1.3], [2.9 → 2.7],
  [`davisputnam p29`], [1.7600], [3.8500], [2.8800], [2.6 → 1.6], [2.8 → 1.8],
  [`davisputnam p36`], [0.0810], [0.1720], [0.1180], [2.6 → 1.5], [6.4 → 3.8],
  [`tab p34`], [0.0850], [0.3400], [0.3250], [4.5 → 3.8], [7.7 → 6.2],
  [`tab p45`], [0.0675], [0.1500], [0.1733], [2.1 → 2.6], [4.9 → 5.7],
  [`tab p55`], [0.4300], [0.8800], [0.9100], [2.0 → 2.1], [2.4 → 2.7],
  [`resolution p34`], [0.0064], [0.1040], [0.1200], [13.9 → 18.8], [41.9 → 46.9],
  [`resolution p46`], [0.1100], [0.5800], [0.6000], [5.8 → 5.5], [8.5 → 7.5],
  [`meson p38`], [0.0650], [0.0620], [0.0810], [0.9 → 1.2], [4.3 → 5.2],
  [`meson p42`], [0.0560], [0.0810], [0.0790], [1.3 → 1.4], [5.6 → 6.4],
  [`meson p43`], [0.0780], [0.0450], [0.0680], [0.5 → 0.9], [3.8 → 4.5],
  [`meson p45`], [0.1330], [0.0900], [0.0950], [0.7 → 0.7], [2.6 → 2.3],
  [`meson p46`], [0.0680], [0.0700], [0.0680], [1.0 → 1.0], [4.9 → 4.5],
  [`complete group`], [0.1700], [0.4550], [0.3900], [2.5 → 2.3], [3.8 → 3.7],
  [`complete_and_simplify group`], [0.1520], [0.4600], [0.3450], [2.8 → 2.3], [4.2 → 3.8],
)

Runs one after the other under this load differ by 15 to 30 %: `tab p45`,
`tab p55` and the MESON problems, which no change touches, move by that
much (`meson p43` 0.045 against 0.068 s), and so do the OCaml times. The
alternated runs given with each change measure the changes better; start
against end, alternated (9 and 7 rounds, load 8): `resolution p34` 0.104
against 0.104 s (the changes of this pass gave it nothing measurable in
the end), `resolution p46` 0.45 → 0.40 s. Reliable gains of the pass:
Davis–Putnam and DPLL (lists of clauses per literal: `davisputnam p29`
2.6 → 1.6, `p36` 2.6 → 1.5, the short DPLL runs 3.1–4.8 → 2.5–3.6),
completion (2.5 → 2.3, 2.8 → 2.3), `resolution p46`.

After the sixth pass (procedure, end run above): under 2 times OCaml, the
first-order Davis–Putnam (1.6, 1.5) besides MESON, `gilmore p45`,
`tautology (ramsey 3 3 6)` and `dplltaut (prime 17)`; about 2, `tab p55`
(2.0 to 2.1); not under 2 times, completion (2.3, 2.3), the short DPLL
runs (2.5 to 3.6), `tautology (prime 7)` (2.8), `dptaut` (3.1, 3.5; the end run
is before the `added` repair of the Davis–Putnam bullet, which brings
`dptaut (ramsey 3 3 6)` back from 1.11 to 0.81 s, against 0.73 at the start), `tab p45` (2.1 to
2.6), `tab p34` (3.8 to 4.5), `resolution p46` (5 to 6) and `resolution
p34` (14 to 19). What remains is the cost of an Elpi goal (0.5 to 1 µs,
against tens of nanoseconds for a step of compiled OCaml), not one
operation: the remaining time of `resolution p34` is spread over the
conversion of 32 disjuncts (`pnf` 167 µs, `setify` 103, `simplify-sets`
130, `cnf-sets` 51 per disjunct) and 126 given-clause steps; indexing the
candidate pairs, the last structural change tried, made it slower.

*Chapters 2 to 4, second batch* (Stålmarck, BDDs, Prolog, equality
elimination, paramodulation; `tools/bench.sh`, median of 3, pinned on one
E-core with `taskset`, load under 3; times of one run of the procedure, in
seconds; Stålmarck's Elpi time includes the trigger tables, about 0.12 s,
which OCaml computes when its module loads):

#table(
  columns: 4,
  [*Example*], [*OCaml* (s)], [*Elpi* (s)], [*procedure*],
  [`stalmarck (prime 11)`], [0.031], [0.40], [12.8],
  [`stalmarck (mk_adder_test 4 2)`], [2.91], [22.3], [7.7],
  [`stalmarck (ramsey 3 3 6)`], [3.65], [21.5], [5.9],
  [`stalmarck (mk_adder_test 6 3)`], [7.21], [145.6], [20.2],
  [`bddtaut (mk_adder_test 4 2)`], [0.336], [4.13], [12.3],
  [`ebddtaut (prime 101)`], [0.117], [1.71], [14.7],
  [`ebddtaut (mk_adder_test 9 5)`], [0.351], [3.34], [9.5],
  [`hornprove p32`], [0.0005], [0.0025], [5.0],
  [`prolog` sort (interpreter)], [0.0175], [0.058], [3.3],
  [`elpi-prolog` sort (rules as clauses of `holds`)], [0.0178 (interpreter)], [0.0215], [1.2],
  [sort as plain Elpi clauses (`plain-sort.elpi`)], [0.0178 (interpreter)], [0.00046], [0.026],
  [`emeson wishnu`], [0.617], [0.660], [1.1],
  [`bmeson ewd`], [0.0046], [0.0075], [1.6],
  [`bmeson wishnu`], [9.13], [2.85], [0.3],
  [`bmeson` group, $x · e = x$], [18.3], [6.97], [0.4],
  [`bmeson` group, $x · i(x) = e$], [62.0], [22.4], [0.4],
  [`paramodulation` idempotent], [0.0105], [0.072], [6.9],
  [`paramodulation ewd`], [0.0020], [0.044], [22],
  [`paramodulation` congruence closure], [0.0110], [0.078], [7.1],
)

The two `elpi-prolog` rows: `elpi-prolog` still runs Harrison's rules,
parsed from strings at each query, as clauses of one generic predicate
`holds`; only the last row is the sort written directly in Elpi. Measured
again for these rows (`tools/bench-sort.sh CORE 5`: everything pinned on
one idle core, median of 5 rounds, `P = (T(R) - F) / R` as above, times of
one sort in ms; load under 6):

#table(
  columns: 3,
  [*What runs*], [*E-core 7*], [*P-core 2*],
  [Harrison's OCaml `prolog`: parses the 10 rules and the goal, searches], [17.3], [13.1],
  [the same OCaml search, rules and goal parsed once (`prolog-noparse`)], [16.4], [12.4],
  [`elpi-prolog`: rules parsed, added as clauses of `holds`, searched], [22.2], [14.9],
  [plain Elpi clauses (`tools/plain-sort.elpi`)], [0.46], [0.33],
)

Parsing is 5 % of Harrison's time; the plain clauses are 36 to 40 times
faster than his interpreter's search (both explore the same search tree:
the same clauses in the same order). The low-power cores 12 and 13 are
slower still (23.1, 21.8, 40.0 and 0.98 ms) and noisier.

== Where the time goes

*The cost of one step.* An Elpi goal costs 0.2 to 0.5 µs (Elpi costs,
below); compiled OCaml does a step of the same procedure in tens of
nanoseconds. A procedure that performs the same steps as Harrison's code
is therefore several times slower in Elpi; it gets close to OCaml only
where Elpi's own machinery (unification, clause indexing, backtracking,
all compiled OCaml inside Elpi) does work that Harrison's code does in its
own functions: MESON, Gilmore, the truth tables since this pass.

*What this pass changed* (call counts from Elpi's trace,
`-trace-on tty stdout -trace-only user:curgoal`, counted by predicate):

- *Truth tables*: a goal per formula, on one unification variable per
  atom, instead of a walk of the formula with hypothetical valuations
  (`tautology (prime 7)` made 129 418 goals, 40 137 of them `eval`).
- *Tableaux*: clause selection by the connective, literals indexed by sign
  and relation, a queue for the formulas: `tab p34` went from 1 057 125
  goals to about 680 000, for the same 103 042 literal steps as OCaml.
- *Definitional CNF*: no filtering of the clauses of a definition when
  its literals are on different atoms (15 of the 60 ms of `dplltaut
  (prime 11)`).
- *Davis–Putnam*: one status hypothesis per literal instead of two
  predicates (p29: 3.55 → 3.19 s).
- *Resolution*: the comparison with OCaml is now with the same procedure.

*What keeps the others above 2 times.*

- *Tableaux* (`tab p34`, 3.8): 354 805 calls of `expand`, 103 038 `=>`
  and 116 000 lookups of a complementary literal, about 0.45 µs per goal;
  OCaml does the whole step in 0.2 µs. Under 2 times needs fewer than one
  Elpi goal per tableau step.
- *Davis–Putnam* (p29, p36: 2.1 to 2.2). The occurrence table costs
  three builtin calls per literal of each removed clause (on p36: 8 992
  `std.int.map.find`, 6 578 `add`, 8 912 `is`, about 3 µs for a find and
  an add, 1.4 µs for an `is`), about half of the procedure. The second
  pass's slowdown of p36 against the first cleaning (which counted
  occurrences at each step instead) is not repaired: on this problem unit
  propagation does most of the work, and the table is updated at each
  propagated literal.
- *Short DPLL runs* (`dplltaut`, 3.5 to 5.2): out of 48 ms for `prime
  11`, the definitional CNF takes about 6 ms and loading its 194 clauses
  into the program 22 ms (about 110 µs per clause: codes of the literals,
  five hypotheses, the occurrence table), more than OCaml's whole 13.6 ms.
- *Completion* (2.4, 2.8): of 0.47 s for `complete` (instrumented run),
  0.23 s orient 1 606 pending pairs (rewriting 0.16 s: the rules are
  clauses, so each rewriting step is a discrimination-tree lookup and a
  renaming of the rule) and 0.18 s compute 522 critical-pair lists.
- *Resolution* (third pass 21, 23; fourth pass 18, 5.8): on p46 Elpi
  makes 88 given-clause steps, OCaml 106. The third pass's 23 µs per
  subsumption test was a misreading: a test takes 5.5 µs, and two thirds
  of `incorporate` went to walking closures when rebuilding lists (see
  Resolution, fourth pass, and "Binding a variable" in Elpi costs).
  After the fourth pass (p46, instrumented run, about 0.45 s): computing
  the resolvents about 0.2 s for 4 177 pairs and 983 resolvents, forward
  subsumption 0.1 s (979 tests, 13 candidate clauses selected per test,
  about 7 µs per candidate: renaming the clause and matching its other
  literals), backward 0.06 s. On p34 the 32 disjuncts of the Skolemised
  negation each start a loop of about 4 steps: turning each disjunct into
  clauses takes 30 ms (`simpcnf`: `setify` and `simplify-sets` on 12
  clauses, 0.6 ms a disjunct), the loops 56 ms, where OCaml takes 7 ms in
  all. The 127 lines against 69 are the price: numbered clauses, three
  kinds of hypotheses per clause, ranks and the queue. Fifth pass: on p34
  Elpi and OCaml make the same search (counts in Fifth pass); per disjunct
  the conversion still costs `pnf` about 165 µs and `simplify-sets` 220
  µs (144 subset tests of 1.5 µs), and each of the 126 given-clause steps
  about 460 µs (findall 40 µs, 16 to 20 µs per pair of clauses against
  4.6 µs in OCaml, about 100 µs per incorporation), where OCaml takes 37
  µs. A union step of `setify` (one clause selection, one `cmp_term`, one
  indexed call) costs 1.5 µs; no single operation dominates: under 2 times
  would need about eight times fewer Elpi goals per OCaml step.
- *Startup*: 0.17 to 0.26 s to parse, compile and check the program, which
  dominates every total ratio.

== Elpi costs

Measured by `tools/costs.elpi` (`elpi -test tools/costs.elpi`): loops of
200 000 iterations (2 000 for the last nine), median of 5, under load 5;
"extra" is the time added to an iteration of the empty loop.

#table(
  columns: 2,
  [*Operation*], [*µs*],
  [call of a one-clause predicate (iteration of the empty loop)], [0.20],
  [extra: call of a fact], [0.11],
  [extra: call of a fact and a cut], [0.14],
  [extra: unification `X = tt`], [0.13],
  [extra: call selecting 1 of 8 clauses by first-argument indexing], [0.15],
  [iteration: 4 failing clause heads with cuts, then the 5th], [0.61],
  [extra: `not` of a failing call], [0.46],
  [loop iteration with `M is N - 1`], [1.37],
  [extra: `std.int.map.find` (100 keys)], [0.46],
  [extra: `std.int.map.find` and `add`], [3.0],
  [extra: `=>` of a fact, then a lookup], [0.61],
  [same, each in the scope of the previous ones (200 000 deep)], [2.7],
  [extra: `std.findall` of 10 solutions, small goal], [31],
  [same, goal holding a list of 1 000 numbers], [795],
  [extra: call of a partial application holding 1 000 numbers], [0.21],
  [extra: call of a lambda capturing 1 000 numbers], [285],
  [extra: `if` with a clause variable in a branch, 1 000 numbers in scope (sixth pass)], [1.0],
  [same, with a spilled call `{one}` in the branch (compiled to `sigma`)], [113],
  [extra: rebuilding (as `std.append`) a list of 100 small elements], [88],
  [same, elements of 200 numbers], [3 900],
  [same, the predicate declared `:nooc` (no occurs check)], [86],
  [extra: walking a list of 100 elements of 200 numbers], [40],
  [extra: passing a list of 20 000 numbers as an argument], [0.7],
  [extra: binding a fresh variable to that list (`X = L`)], [3 400],
  [same, by `unsound_unif` (no occurs check)], [1.6],
)

A cost met in the fifth pass and explained in the sixth: in
`completion.elpi`, writing `std.append Cs {std.flatten Pss} Cs1` (a spilled
call, in the else branch of an `if`, `Cs` holding the pending pairs) instead
of `std.flatten Pss Ps1, std.append Cs Ps1 Cs1` made `complete` 3 times
slower (3.50 against 1.25 s for two runs in the sixth pass), with the same
results. `elpi -print` shows the cause: a spill inside a nested goal becomes
`sigma c0\ std.flatten Pss c0, std.append Cs c0 Cs1, rule-of E1 R1, R1 =>
completing [E1|Eqs] Def Cs1 R`, and running a `sigma` copies its body with
the data bound to the clause variables in it (`Cs`, `Eqs`, `Def`): the
"lambda capturing 1 000 numbers" line of the table is the same operation.
The fifth pass's small test had no bound data in the branch. The code keeps
`std.flatten [Cs|Pss] Cs1`, and spills are kept out of nested goals where
the clause variables hold large data (Sixth pass).

Requests for Elpi that these measurements support, in the order of their
effect on the examples:

+ *Binding a variable without walking the term.* (Fifth pass: the walk is
  the occurs check; `:nooc` removes it, see Fifth pass.) Binding a unification
  variable walks the bound term (0.17 µs per node), even when it is
  ground: rebuilding a list of 100 elements of 200 numbers costs 45 times
  more than one of small elements, and the third-pass resolution lost two
  thirds of its time to it. The findall and lambda costs below may come
  from the same walk (not measured apart). A ground flag on terms, or skipping the walk when
  the variable is at the current depth, would remove it.
+ *Cheaper `is` and map builtins.* `is` costs about 6 calls of a
  predicate, `std.int.map.add` about 12; Davis–Putnam spends half its time
  in them. An increment or a decrement as a dedicated builtin, or a
  mutable integer table local to a search branch, would serve.
+ *`=>` in deep scopes.* Adding a hypothesis costs 0.6 µs, but 2.7 µs at
  the bottom of 200 000 nested ones; Davis–Putnam and the tableaux run
  under thousands.
+ *`findall` without copying the goal.* 3 µs per solution with a small
  goal, 80 µs when the goal holds 1 000 numbers: `findall` copies its whole
  goal for each solution (see `solutions` in `lib.elpi` for the
  work-around).
+ *Beta-reduction without copying captured data.* A lambda that captures
  1 000 numbers costs 285 µs per application, a partial application 0.2 µs.
  The same copy happens for every `sigma` run, and so for every call
  spilled inside a nested goal (sixth pass): 113 µs for a spill in an
  `if` branch with 1 000 numbers in scope, 1 µs with a clause variable
  instead (`tools/costs.elpi`, minimal reproduction: `spill-in-if` and
  `var-in-if`). Copying only the terms that contain the bound variable
  (not the instantiated clause variables) would remove it.
+ *Startup.* 0.2 s for 2 000 lines (parsing 0.035, compilation 0.10, type
  checking 0.05, determinacy checking 0.05 s), the whole OCaml run of most
  examples being under 0.1 s; a cache of the compiled program would make
  the total ratios close to the procedure ones.

A last cost, measured in the second pass and followed as a rule in the code:
binding an output argument in a clause head before a test walks the bound
term even when the test then fails. With `replace Cl [C|Cs] [Cl|Cs] :-
subsumes Cl C, !.`, each position of the list walked its rest (12.7 s of
15 s in `resolution p46` then); on 200 positions of a list of large terms,
binding in the head took 96 s, binding after the cut 4 s. Outputs are bound
after the tests.


*Chapter 5* (`tools/bench.sh`, median of 3, pinned on one efficiency core,
load under 4 on 14 cores; the problems in `tests/qe-problems.elpi`, the
Elpi driver `tools/bench-ch5.elpi`; times of one run of the procedure in
seconds):

#table(
  columns: 4,
  [*Example*], [*OCaml* (s)], [*Elpi* (s)], [*procedure*],
  [`aedecide` (group, decidable.ml)], [0.85], [10.8], [12.7],
  [`integer_qelim` (stamp problem, cooper.ml)], [1.09], [21.6], [19.7],
  [`complex_qelim` (quadratic, complex.ml)], [0.119], [3.62], [30.5],
  [`polynate` (Lagrange 8 squares, complex.ml)], [0.0146], [0.478], [32.7],
  [`real_qelim` (quadratic, real.ml)], [0.268], [8.43], [31.5],
  [`grobner_decide` (resultant, grobner.ml)], [0.0025], [0.696], [276],
  [`wu` (Simson, geom.ml)], [0.0396], [1.13], [28.5],
)

Chapter 5 is arithmetic: `cooper`, `complex`, `real`, `grobner` and `geom`
spend their time on small integers and rationals (each an Elpi goal or
several, about 1 µs each, where OCaml takes a few nanoseconds) and on
numerals read from and written to decimal strings (about 15 µs a read
before the seventh pass, 8 µs after). The figures above are those before
the seventh pass; after it the procedures are 9 to 19 times slower than
OCaml's, `grobner_decide` 98 times (see Seventh pass).

== Line counts

Lines without blank lines and comments (OCaml without its example sections;
Elpi: port → first cleaning → second pass → third pass (→ fourth pass for resolution and tableaux → fifth pass for `lib`, `prop`, `fol`, `resolution` → sixth pass for `lib`, `prop`, `dp`, `resolution`, `completion`; each `:nooc` attribute counts as a line); the third pass moved
the closures into `fol.elpi` and iterative deepening into `lib.elpi`):

#table(
  columns: 4,
  [*File*], [*OCaml*], [*Elpi*], [*Examples passing*],
  [`intro.ml`], [78 (with the lexer)], [64 (+ the lexer, 19 lines of `formulas.elpi`)], [22/22],
  [`formulas.ml` + parser/printer of `fol.ml`, lexer of `intro.ml`], [≈ 205], [163 (+ `lib.elpi` 32 → 48 → 47 → 72 → 80)], [—],
  [`prop.ml`], [152], [156 → 173 → 179 → 195 → 207], [19/19],
  [`propexamples.ml`], [73], [81 → 81], [6/6],
  [`defcnf.ml`], [46], [25 → 37 → 46 → 47], [defcnf part of `dp`],
  [`dp.ml`], [103 (with `dpli`, `dplb`)], [49 → 92 → 137 → 138 → 157], [13/13],
  [`fol.ml`], [164 (with parser, printer, semantics)], [50 → 64 → 82 → 83], [—],
  [`skolem.ml`], [87], [54], [5/5],
  [`herbrand.ml`], [58], [50 → 54 → 49], [9/9],
  [`unif.ml`], [22], [2], [4/4],
  [`tableaux.ml`], [51], [34 → 35 → 46 → 32 → 35], [125/125],
  [`resolution.ml`], [103], [55 → 71 → 69 → 127 → 122 → 132], [12/12],
  [`meson.ml`], [57], [35], [59/59],
  [`cong.ml`], [34], [21], [4/4],
  [`rewrite.ml`], [12], [10 → 11 → 16 → 14], [1/1],
  [`order.ml`], [21], [19 → 24], [completion tests],
  [`completion.ml`], [81], [58 → 62 → 83 → 85], [9/9],
  [`stal.ml`], [122], [189], [19/19],
  [`bdd.ml`], [85], [113], [13/13],
  [`prolog.ml`], [36], [69 (with `elpi-prolog`)], [10/10],
  [`skolems.ml`], [13], [13], [2/2],
  [`equal.ml`], [36], [54], [7/7],
  [`eqelim.ml`], [49], [68], [12/12],
  [`paramodulation.ml`], [35], [30], [4/4],
  [`decidable.ml`], [91], [141], [16/16],
  [`qelim.ml`], [67], [82], [31/31],
  [`cooper.ml`], [164], [148 (+ `num.elpi` 80)], [51/51],
  [`complex.ml`], [144], [157], [71/71],
  [`real.ml`], [100], [166], [11/11],
  [`grobner.ml`], [98], [134], [20/20],
  [`geom.ml`], [71], [91], [36/36],
  [`interpolation.ml`], [53], [94 (+ `dp_refine` of `herbrand.ml`)], [11/11],
  [`combining.ml`], [119], [148], [25/25],
  [`lcf.ml`], [79], [70], [25 kernel tests],
  [`lcfprop.ml`], [169], [166], [3/3],
  [`folderived.ml`], [93], [87], [16/16],
  [`lcffol.ml`], [137], [200], [76/76],
  [`tactics.ml`], [140], [167], [15/15],
  [`limitations.ml`], [375], [461], [19/19],
)
