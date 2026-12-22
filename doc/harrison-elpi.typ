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

*Third pass.* The second pass kept a valuation as hypotheses `true-atom A`
and evaluated with a predicate `eval` walking the formula: at each of the
2#super[k] valuations, a clause selection per connective and a search of
the hypotheses per atom (`tautology (prime 7)`: 129 418 Elpi goals, 40 137
of them `eval`). The goal is now built once and only run per valuation.
CPU time of the procedure (`tools/bench.sh`, median of 3): `tautology
(prime 7)` 0.036 → 0.011 s, `tautology (ramsey 3 3 6)` 1.22 → 0.28 s, now
faster than OCaml's 0.39 s, whose valuation is a chain of closures looked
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
  `C` is a hypothesis `clause C`, with one hypothesis `in-clause L C` for
  each of its literals, so "the clauses containing `L`" is a query, not a
  scan of the clause list. Clauses are added once, with `add-clauses`; a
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
    (status L removed, status NL deleted) => units {std.findall (in-clause NL C_)} K T2.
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
  `split`) a set of literals of each clause and unifies them with Elpi's
  unification; all resolvents are the solutions of this relation:
  ```
  resolvent C1 C2 R :- fresh-instance C1 L1, fresh-instance C2 L2,
    split L1 [P|S1] Rest1, std.forall S1 (q\ q = P),
    split L2 [N|S2] Rest2, complementary P N, std.forall S2 (q\ q = N),
    close {nub {std.append Rest1 Rest2}} R.
  ```
- *`pi` replaces matching.* `C` subsumes `D` when a fresh instance of `C`
  unifies into `D` taken with fresh constants for its variables (`pi`): the
  unification can only instantiate `C`, so it is matching.
- The given-clause loop keeps the order of the OCaml one (new clauses
  incorporated from the right).
- *A signature filter before subsumption.* Each unused clause carries the
  sorted set of its signed predicate names; `C` can only subsume `D` if its
  set is included in the one of `D`, a merge test that instantiates nothing,
  and only then is the unification tried.

*Third pass: the OCaml reference.* Harrison's set-of-support `resolution`
is defined at the end of `resolution.ml` inside an example section
(`START_INTERACTIVE` … `END_INTERACTIVE`), so the batch build of the OCaml
code, like Harrison's own, ends with the plain given-clause `resolution`
(no set of support). The timings of the first two passes compared the Elpi
set of support with that other procedure; `tools/ocaml/bench.ml` now
defines the set-of-support version and times it. On p46 both make about
the same number of given-clause steps (88 in Elpi, 106 in OCaml, which
orders its clauses differently), and the OCaml set of support takes 0.11 s
where its plain version takes 1.1 to 1.6 s: the Elpi version is about 18
times slower than OCaml, not 2. In Elpi, 1.8 s of the 2.2 s go to
`incorporate`, about 1.9 ms per new clause, which is tested for
subsumption against the given clause and the 200 to 230 unused clauses
(8 µs per unused clause, filter and unification included). A fresh
instance of a closure is now made in one walk (`fresh-instance`), where
it counted the binders, built a tuple of unknowns with an `is` per
binder, and applied the closure to it.

*Before the cleaning* (55 lines) every subsumption test against the
unused clauses ran the unification, closing a clause took a search and a
copy through a hypothetical clause per variable, and `replace` bound its
output in the clause head before its test (see "Where the time goes"). 55 → 71 lines.

*Tests* (`tests/resolution-examples.elpi`): `resolution` succeeds on the
problems that the OCaml code solves within 30 s among those tried
(davis_putnam_example, p18, p20, p24, p26, p29, p34, p36, p46) and
`presolution` on p20 and p34; p38, p43, p45 and Łoś take over 30 s in OCaml
and are not tested.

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

*Left.* The equality chapter's `equal.ml` (equality axioms for the other
provers) and `paramodulation.ml` are not translated.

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

= Timings and line counts

Times in seconds, wall-clock medians of 5 runs on the same machine. OCaml
is Harrison's code compiled by `ocamlopt`. "Port" is the Elpi code as the
porting agent left it (3 runs, from the first cleaning's measurements);
"first" is the first cleaning (commit `a950132`) and "second" the second
pass, measured in the same run, alternating, under load 13 to 17 on 14
cores. OCaml was measured in that run for the first-order and completion
rows; the propositional rows keep the OCaml times of the first cleaning's
run (load 5 to 14), so their ratios are pessimistic. Under this load the
first cleaning's times are 1 to 1.9 times those measured in its own run
(`davisputnam p29` 4.3 → 8.5 s): only the columns of one run compare, and
differences under about 30 % are noise.

#table(
  columns: 6,
  [*Example*], [*OCaml*], [*port*], [*first*], [*second*], [*second / OCaml*],
  [`tautology (prime 7)`], [0.005], [0.046], [0.061], [0.035], [7],
  [`tautology (ramsey 3 3 6)`], [0.35], [0.98], [1.47], [1.58], [4.5],
  [`dptaut (prime 11)`], [0.047], [5.8], [0.50], [0.23], [4.8],
  [`dplltaut (prime 11)`], [0.013], [0.25], [0.091], [0.106], [8],
  [`dplltaut (prime 9)` (false)], [0.015], [0.23], [0.123], [0.054], [3.6],
  [`dplltaut (prime 13)`], [0.015], [0.24], [0.106], [0.087], [5.8],
  [`dplltaut (prime 17)`], [0.126], [2.3], [0.19], [0.145], [1.2],
  [`dptaut (ramsey 3 3 6)`], [0.33], [27.9], [1.34], [1.09], [3.3],
  [`dplltaut (ramsey 3 3 6)`], [0.012], [0.064], [0.116], [0.093], [7.8],
  [`gilmore p45`], [0.27], [19.1], [0.46], [0.45], [1.6],
  [`davisputnam p29`], [2.19], [20.1], [8.5], [7.3], [3.3],
  [`davisputnam p36`], [0.108], [1.9], [0.18], [0.24], [2.2],
  [`tab p34`], [0.120], [1.05], [0.93], [0.99], [8.2],
  [`tab p45`], [0.123], [0.58], [0.67], [0.57], [4.6],
  [`tab p55`], [0.74], [3.9], [3.30], [2.75], [3.7],
  [`resolution p34`], [0.008], [0.21], [0.22], [0.21], [26],
  [`resolution p46`], [2.14], [6.0], [4.19], [4.42], [2.1],
  [`meson p38`], [0.094], [0.102], [0.117], [0.113], [1.2],
  [`meson p42`], [0.090], [0.114], [0.181], [0.150], [1.7],
  [`meson p43`], [0.123], [0.101], [0.150], [0.191], [1.6],
  [`meson p45`], [0.176], [0.121], [0.227], [0.142], [0.8],
  [`meson p46`], [0.083], [0.105], [0.144], [0.149], [1.8],
  [`complete` (group theory)], [0.26], [1.74], [0.99], [0.70], [2.7],
  [`complete_and_simplify` (group theory)], [0.23], [1.81], [0.77], [0.58], [2.5],
)

The wall-clock medians above are too noisy to show changes under 30 %.
The second pass was also measured by CPU time, repeating a run `R` times
in one process (user time, minus the time of a run with `R = 0`, divided
by `R`), alternating the two versions, under the same load:

#table(
  columns: 3,
  [*Example*], [*first → second (s per run)*], [*change*],
  [`dptaut (prime 11)`], [0.7–1.2 → 0.36], [2 to 3 × faster],
  [`dplltaut (ramsey 3 3 6)`], [0.13–0.14 → 0.05–0.07], [about 2 × faster],
  [`dplltaut (prime 17)`], [0.23–0.39 → 0.18–0.23], [about 1.4 × faster],
  [`dplltaut (prime 11)`], [about equal], [defcnf faster, DPLL 1.5 × slower],
  [`davisputnam p29`], [7–10 → 6–7.4], [1.2 to 1.3 × faster],
  [`davisputnam p36`], [0.18 → 0.24], [1.3 × slower],
  [`tab p34`], [0.67–1.21 → 0.60–0.98], [about 1.2 × faster],
  [`complete`, numbering only (wall)], [0.95–1.14 → 0.70–0.80], [1.3 × faster],
  [`complete`, with `rewrite` (wall)], [0.79–0.90 → 0.48–0.51], [1.7 × faster],
  [`complete_and_simplify` (wall)], [0.69–0.72 → 0.39–0.46], [1.7 × faster],
)

`davisputnam p36` is slower: it does the same 893 assumptions as the first
cleaning, but keeping the table costs about 80 µs per assumption (a
`findall` and the map operations for the removed clauses), more than the
counting it saves on this problem, where unit propagation does most of the
work; it also makes 63 pure-literal and splitting steps instead of 39, as
the pure-literal rule now covers negative-only atoms.

== Where the time goes

*The cost of one step.* An Elpi predicate call costs about 1 µs: a loop of
one million iterations (`loop N :- M is N - 1, loop M`) takes 1.1 to 1.6 s.
A builtin call costs more: `std.int.map.add` 4 to 6 µs, `find` 2 to 3 µs,
`is` 2 to 4 µs, measured under load, against about 0.5 µs for a call of
an Elpi predicate with one clause. Compiled OCaml does such a step in
nanoseconds. A procedure that performs the same steps as Harrison's code is
therefore far slower in Elpi; it gets close to OCaml only where Elpi's
built-in machinery (unification, clause indexing, `findall`, `cmp_term`,
all in OCaml inside Elpi) does work that Harrison's code does in its own
functions, as in MESON, Gilmore and resolution on p46.

*The examples still above 2×* are of two kinds.

- *Short runs* (OCaml under 0.02 s: `tautology (prime 7)`, `dplltaut` on
  prime 9 to 13 and ramsey, `resolution p34`) pay fixed costs that are
  small in OCaml: parsing, the definitional CNF (now built clause by clause,
  about 0.025 to 0.05 s for `prime 11`'s 51 definitions, measured by CPU
  repetition) and the numbering of the literals.
- *Tight search loops.* `tab p34` makes 251 769 calls of `tableau`, the
  same search as OCaml, at about 3 µs each; the unary bound removed two
  builtin calls per universal formula, not the cost of the call, the
  `std.append` and the hypothetical clause of each step. The first-order
  Davis–Putnam on p29 visits 157 841 clauses and makes 219 000 decrements
  of the table, each a builtin map operation of 2 to 5 µs. Resolution on
  p46 makes 163 290 signature tests between unused clauses and 63 808
  subsumption tests (instrumented run); a signature made of booleans
  instead of sorted names was tried and was not faster. Completion still
  spends about 0.28 s in its 1 030 critical-pair computations and about
  0.44 s orienting 1 607 pairs (instrumented run, load 13): each orientation
  normalises both sides with the rules as clauses, then compares them with
  the path order, a walk of about 2.5 µs per node.

*Three Elpi costs found by the profiling*, each measured on a small
program, and the rule followed in the code:

- `std.findall` copies its whole goal for every solution. With the data of
  the relation in the goal (a clause set, a DNF), collecting `n` solutions
  over data of size `m` costs `n m`. `solutions` in `lib.elpi` puts the
  relation in a hypothetical clause `solution K x :- P x` and runs `findall`
  on `solution K X`, whose goal is small. This made the old Davis–Putnam and
  Gilmore quadratic.
- Applying a lambda copies its body, data captured included: 1 000
  applications of a lambda that captures a list of 32 terms of 4 096 nodes
  take 14 s, against 0.12 s for a partial application of a named predicate.
  Higher-order arguments that are applied often (continuations, filters) are
  partial applications.
- Binding an output argument in a clause head walks the bound term: with
  `replace Cl [C|Cs] [Cl|Cs] :- subsumes Cl C, !.`, every position of the
  list walked its rest before the test failed (12.7 s of 15 s in
  `resolution p46`). On 200 positions of a list of large terms, binding the
  output in the head took 96 s, binding it after the cut 4 s. Outputs are
  bound after the test.

In the first cleaning, `tableaux.elpi` and `rewrite.elpi` only gained index declarations and a
closing clause written as an indexed query; neither changed their times
measurably.

Lines without blank lines and comments (OCaml without its example sections;
Elpi before → after the cleaning):

#table(
  columns: 4,
  [*File*], [*OCaml*], [*Elpi*], [*Examples passing*],
  [`formulas.ml` + parser/printer of `fol.ml`, `intro.ml`], [≈ 205], [163 (+32 → 48 `lib.elpi`)], [—],
  [`prop.ml`], [152], [156 → 173], [19/19],
  [`propexamples.ml`], [73], [81 → 81], [6/6],
  [`defcnf.ml`], [46], [25 → 37 → 46], [defcnf part of `dp`],
  [`dp.ml`], [103 (with `dpli`, `dplb`)], [49 → 92 → 137], [13/13],
  [`fol.ml`], [164 (with parser, printer, semantics)], [50 → 64], [—],
  [`skolem.ml`], [87], [54], [5/5],
  [`herbrand.ml`], [58], [50 → 54], [9/9],
  [`unif.ml`], [22], [2], [4/4],
  [`tableaux.ml`], [51], [34 → 35 → 46], [125/125],
  [`resolution.ml`], [103], [55 → 71], [11/11],
  [`meson.ml`], [57], [35], [59/59],
  [`cong.ml`], [34], [21], [4/4],
  [`rewrite.ml`], [12], [10 → 11 → 16], [1/1],
  [`order.ml`], [21], [19 → 24], [completion tests],
  [`completion.ml`], [81], [58 → 62 → 83], [9/9],
)
