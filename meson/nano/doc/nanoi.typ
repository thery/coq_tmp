#set document(title: "nanoi: an intuitionistic non-clausal connection prover in λProlog")
#set page(paper: "a4", margin: 2.2cm, numbering: "1")
#set text(size: 10.5pt, lang: "en", region: "gb")
#set heading(numbering: "1.1")
#show raw.where(block: true): block.with(fill: luma(245), inset: 6pt, radius: 3pt, width: 100%)

#align(center)[
  #text(size: 16pt, weight: "bold")[nanoi: an intuitionistic non-clausal connection prover in λProlog]
  #v(2pt)
  `meson/nano` (branch `meson-nanoi`)
]

This document describes `nanoi.elpi`, an intuitionistic first-order
prover after Otten's nanoCoP-i, written in λProlog and run with the
standalone Elpi interpreter (Elpi 3.7.1). It reuses the design of the
classical `nano.elpi` (see `nano.typ`): the matrix is the formula tree,
the search context is extended with `=>`, copies are applications of
binders. What is new is the prefix of every literal and the prefix
equations, which are Elpi constraints. The propositional certificates are
translated into certificates of the Rocq checker `icheck`
(`MesonIConn.v`, branch `meson-sound`), and checked by Rocq.

= The calculus

nanoCoP-i implements Otten's intuitionistic non-clausal connection
calculus (J. Otten, "Non-clausal Connection-based Theorem Proving in
Intuitionistic First-Order Logic", ARQNL 2016, CEUR-WS 1770; "The nanoCoP
2.0 Connection Provers for Classical, Intuitionistic and Modal Logics",
TABLEAUX 2021). It is the classical non-clausal calculus (start,
reduction, extension with β-clauses, decomposition) with one more
condition: in each connection the two literals have unifiable *prefixes*.

A prefix is a string of prefix constants and prefix variables; it names a
world of a Kripke model, a constant standing for →-right, ¬-right,
∀-right, a variable for →-left, ¬-left, ∀-left (ARQNL 2016, Table 1):

#table(
  columns: 3,
  [*node*], [*children get*], [*here*],
  [$(A -> B)^0$, $(not A)^0$, $(forall x. A)^0$], [$p a$, $a$ a new constant], [`pc Q Xs P`],
  [$(A -> B)^1$, $(not A)^1$, $(forall x. A)^1$], [$p V$, $V$ a new variable], [a `nu` binder],
  [atom $A^0$, $A^1$], [own constant, own variable], [added at the connection],
)

A constant is Skolemized over the term and prefix variables above it,
and a δ node's Skolem term carries its prefix. Two more conditions then
make a matrix proof an intuitionistic one: the occurs check of term and
prefix unification, and the *domain condition*: a term variable whose
node has prefix $p$ may only be bound to a term whose Skolem terms have
prefixes that are initial parts of $p$ (Otten, TABLEAUX 2005, Lemma 1).

Here negation is $A -> bot$ and $A <-> B$ is $(A -> B) and (B -> A)$, as in
`icheck`, so that the positions of the two trees agree.

= nanoCoP-i's Prolog approach

nanoCoP-i 2.0 (`nanocopi20.pl`, 262 lines, read for this work) builds an
indexed matrix where each clause lists its free (term and prefix)
variables, asserts every literal with its β-clause in the database
(`lit/4`), and copies a clause by retrieving it (Prolog renames the
variables). The search predicate carries the path, the path indices, the
lemmata, and returns two lists: the prefix equations `PreS` and the term
variables with their prefixes `VarS`. Each connection is checked alone,
without binding anything:

```
\+ \+ prefix_unify([Pre=PreN]), PreS3=[Pre=PreN|PreS1]
```

and only when the whole proof is found are all equations solved and the
domain condition checked:

```
prove(Cla1,Mat,[],[I^0],PathLim,[],PreS,VarS,Set,Proof),
append(VarS,VS,VarS1), domain_cond(VarS1), prefix_unify(PreS).
```

`prefix_unify` is Otten and Kreitz's T-string unification (rules R1-R10,
ARQNL 2016, Fig. 4). Iterative deepening is driven by a flag asserted when
the path bound refuses an extension; restricted backtracking (`cut`) and
the strategy `[cut,comp(6)]` (restricted up to path length 6, then a
complete restart) are the default.

= The λProlog version

== The prefixed matrix

The tree of `nano.elpi` gets a prefix in each literal and a binder `nu`
for each prefix variable; δ nodes are Skolemized away:

```
type lit pol -> form -> pre -> tree.        % a literal and its prefix
type gamma pre -> (ind -> tree) -> tree.    % a term variable (its prefix)
type nu (pre -> tree) -> tree.              % a prefix variable
type cat pre -> pre -> pre.                 % concatenation
type pc list dir -> list ind -> pre -> pre. % a prefix constant
type sk list dir -> list ind -> pre -> ind. % a Skolem term
```

Prefix variables are Elpi unification variables of type `pre`: the
prefix $p V$ is `cat P V`. A constant and a Skolem term are named by the
position of their node (as `icheck` names constants), with the term
variables and the prefix above them as Skolem arguments. Two clauses of
the translation:

```
tree-of Xs Q p0 (imp A B) Pre (alpha TA TB) :-
  two Xs Q p1 A p0 B (cat Pre (pc Q Xs Pre)) TA TB.
tree-of Xs Q p1 (imp A B) Pre (nu v\ beta (TA v) (TB v)) :-
  pi v\ two Xs Q p0 A p1 B (cat Pre v) (TA v) (TB v).
```

A copy of a `nu` node is, like a copy of a `gamma` node in `nano`, the
application of its body to a new variable, named by a `pi`-bound copy
name:

```
prove D (at Q (nu B)) (c-nu V C) :-
  pi k\ copy-of Q k (pv V) => prove D (at [inst k (pv V)|Q] (B V)) C.
```

The literal index of `nano` abstracts the atom, the prefix and the way of
each literal over the variables above it; an extension unifies the atom,
then states the prefix equation, then walks the way, taking at each
`gamma` or `nu` node a copy in use or a new one:

```
connect-lit D Q P A Pre (c-ext R W) :-
  limit N, D < N, regular P A Pre, flip P P', literal P' B Pr Ws0,
  inst B Vs A, inst Pr Vs Pre', connect P Pre Pre' W, inst Ws0 Vs Ws,
  E is D + 1, on-path Q P A Pre => place E [] Ws [] [] R.
connect p0 Pre Pre' W :- group G, prefix-eq G (cat Pre' W) Pre.
```

The own symbols of the atoms are left out, as in nanoCoP-i's code: the
prefix of the polarity-1 literal, followed by a new variable `W`, must
equal the prefix of the other one.

== Prefix equations as constraints

This is where Elpi's constraints replace a Prolog device: the lists
`PreS` and `VarS` that nanoCoP-i threads through every call. An equation
is stated where the connection is made and lives in Elpi's constraint
store, which, like the `=>` context, is undone on backtracking:

- *forced steps are done at once*: equal first and last characters are
  removed (two constants must be the same, so their Skolem arguments are
  unified), an empty side makes the other side's variables empty, a lone
  variable is bound to the other side;
- *the rest is suspended* with `declare_constraint`, keyed on its
  variables: it is woken up, and simplified again, as soon as one of them
  is bound, by another equation or by term unification;
- before suspending, the equation alone is checked to have a solution, on
  a copy with fresh variables (nanoCoP-i's `\+ \+ prefix_unify`).

```
settle _ [V] Ds :- var V, !, bind V Ds.
settle G Cs Ds :-
  solvable Cs Ds,
  std.filter {std.append Cs Ds} (x\ var x) Vs,
  declare_constraint (equation G Cs Ds) G Vs.
```

Since Elpi 3.1 a suspended goal must be deterministic, so the remaining
equations cannot be solved by the woken goals themselves. They all share
one more key, the *group* `G` of the search; at the end, two CHR rules
gather them into a list, which is solved in the main search, with
backtracking into the proof if it has no solution:

```
constraint equation domain gather close {
  rule \ (equation G Cs Ds) (gather G Es) <=> (Es = [eqn Cs Ds | Es1], gather G Es1).
  rule \ (gather G Es) (close G) <=> (Es = []).
}
label G :- gather G Es, close G, solve-all G Es.
deepen N _ T C :- limit N => group G => (prove 0 (at [] T) C, label G).
```

The domain condition is a constraint too, declared when a copy of a
`gamma` node is made and woken up when its variable is bound; a Skolem
term in the value adds the prefix equation "its prefix is an initial part
of the variable's prefix":

```
domain G (uvar as X) P :- !, declare_constraint (domain G X P) X.
domain G (sk _ _ Ps) P :- !, prefix-eq G (cat Ps _) P.
domain G T P :- constant T _ Args, std.forall Args (a\ domain G a P).
```

*Why not T-string unification.* Otten's R1-R10 assume that the prefix
variables are unbound and that the strings have the T-string property
(the same constant is preceded by the same string). Binding variables as
soon as an equation forces it breaks this: R1-R10 fail on
$[a, V, b] = [W, b]$ (solution $W = a V$). With them, the search missed
the shortest proof of
$(((p -> q) -> r) -> r) -> ((p -> q) -> r) -> ((p -> r) -> r)$ (path
length 2), found at length 3 after 13 s. They are replaced by a
complete solver that splits the first variable (empty, or a character
followed by a new variable, or another variable):

```
split [V|S] [C|T] :- const C, !, (V = eps, unify S [C|T] ; split-var V C S T).
split [V|S] [U|T] :-
  (V = U, unify S T ; split-var V U S T ; split-var U V T S).
```

It may give the same solution twice and is not known to terminate when a
variable occurs on both sides at different places; no such case was met.

*A check that did not pay.* Checking each new equation together with the
equations it wakes up (no fresh copy) prunes much more, but nests one
search in each woken equation: on de Bruijn's formula SYJ201+1.001 it
made each extension cost about 0.25 s. The single-equation check is kept.

== Elpi features and the Prolog devices they replace

#table(
  columns: 2,
  [*λProlog / Elpi*], [*nanoCoP-i's Prolog device*],
  [`nu` and `gamma` binders, copy = application], [`copy_term` and database retrieval for clause copies],
  [`pi` for copy names], [clause indices and instance numbers `I^K`],
  [positions name constants and Skolem terms], [Skolem terms `I^FreeV` built from counters],
  [`=>` for the path, the copies in use, the index, the bound], [path and index arguments, `assert`/`retract`],
  [prefix equations in the constraint store, forced steps on binding], [the list `PreS` returned by every call, solved at the end],
  [domain condition as a constraint on the term variable], [the list `VarS` and `domain_cond` at the end],
  [CHR rules gathering the equations], [`append` of the returned lists],
  [Elpi's unification with occurs check], [`unify_with_occurs_check`],
)

Prolog devices left: `not` (atoms, regularity, β-clause, the solvability
check), `==` (regularity), `var`/`uvar` patterns on characters, cuts
(restricted backtracking, committed simplifications).

== Search strategy

As nanoCoP-i's default `[cut,comp(6)]`: restricted backtracking (a
literal is closed once) up to path length 6, then a complete search up to
20. The iterative deepening raises the bound only if a probe search hits
it (as in `nano`); the probe ignores prefix equations. Lemmata are not
implemented.

```
prove D (at Q (lit P A Pre)) C :- restricted, !, connect-lit D Q P A Pre C, !.
prove D (at Q (lit P A Pre)) C :- connect-lit D Q P A Pre C.
nanoi F C :-
  tree-of [] [] p0 F eps T, index T Ls,
  Ls => (restricted => deepen 1 6 T C ; deepen 1 20 T C).
```

= Certificates

`nanoi F C` returns a derivation. A route leads from the root to a literal;
in an extension, the steps through β nodes not covered by the path carry
the proof of the other child (the β-clause), and copies are given by their
values:

```
type go dir -> step.              % α node, or β node covered by the path
type go-beta dir -> cert -> step. % β node: the other child's proof
type go-gamma ind -> step.        % copy of a term variable
type go-nu pre -> step.           % copy of a prefix variable
type c-axiom cert.
type c-beta cert -> cert -> cert.
type c-alpha dir -> cert -> cert.
type c-gamma ind -> cert -> cert.
type c-nu pre -> cert -> cert.
type c-red list step -> pre -> cert.  % reduction: route to the path literal
type c-ext list step -> pre -> cert.  % extension: route to the literal
```

The last argument `W` of `c-red` and `c-ext` is the end of the
polarity-0 prefix after the polarity-1 prefix. After the final solving
the prefixes are ground, except for variables left free, which are read
as empty.

== Mapping to `icheck`

`icheck` (`MesonIConn.v`, propositional, soundness theorem `icheck_sound`
for finite Kripke models) names nodes by positions (lists of booleans,
root first), prefix constants by the position of their node, and gives
each prefix variable a ground value in a substitution keyed by position.
`toicheck.elpi` walks a certificate with `icheck`'s own state (position,
substitution, path):

#table(
  columns: 2,
  [*nanoi*], [*icheck*],
  [`c-axiom`], [`ITrue`],
  [`c-alpha D C`], [`IAlpha (D == right) T`],
  [`c-nu V (c-beta C0 C1)` at $(A -> B)^1$], [`IBeta V T0 T1` (value of the variable)],
  [`c-beta C0 C1` elsewhere], [`IBeta [::] T0 T1`],
  [`c-red R W`], [`IConn v y sy IDone`],
  [`c-ext R W`], [`IConn v y sy ts`],
  [`pc Q _ _`], [the position of `Q`, Skolem arguments dropped],
)

In `IConn v y sy ts`: `y` and the values of `sy` come from the route; the
own symbols are restored: if the current literal $x$ has polarity 1, its
variable is $v = W y$; otherwise $v$ is empty and `sy` maps $y$ to $W x$.
A reduction is a connection to the path literal's position whose
β-clause is empty (`icheck` covers every β node on the way by that
literal). The list `ts` follows `icheck`'s `isibs`: `icheck` covers a β
node when a path literal lies below it with the same ground prefix there;
a node covered in `nanoi` (same copy) is covered in `icheck`, and a proof
of a node covered only in `icheck` (two copies with equal values) is
dropped.

*Checked.* `icheck-test.elpi` prints a Rocq file for the 18 valid
propositional problems of `problems-i.elpi`, `benchi/rocq.sh` one per
proved ILTP problem; Rocq (`by vm_compute`) accepts all of them (18 and
42, below). Changing one constant in one certificate makes Rocq reject it.

First-order certificates (`c-gamma`, `go-gamma`, Skolem terms) have no
checker yet: `icheck` is propositional.

= Tests and results

`problems-i.elpi`: 18 intuitionistic propositional theorems, 11
classical-only or invalid formulas (excluded middle, Peirce, $not not A -> A$,
$(A -> B) or (B -> A)$, de Morgan, ...), 10 first-order theorems and 7
first-order classical-only formulas (drinker, constant domain,
$not not forall x. A or not A$, $forall x not not A -> not not forall x A$, ...).
`./testi.sh`: all 46 as expected, each under 0.2 s.

*ILTP v1.1.2 propositional* (274 problems, `benchi/run.sh`, 10 s CPU
each, `nice -n 19`, 8 GB, 4 jobs on a 14-core machine with load 10 to
15, so times are inflated; translator copied from branch `meson-nanobench`):

#table(
  columns: 6,
  [*status*], [*problems*], [*proved*], [*no proof (bound 20)*], [*timeout*], [*proof time sum / max*],
  [Theorem], [128], [42], [0], [86], [17.0 s / 8.6 s],
  [Non-Theorem], [109], [0], [24], [85], [–],
  [Unsolved], [37], [0], [0], [37], [–],
)

No wrong answer: no Non-Theorem is proved, and the 42 certificates are
checked by Rocq. Proved: SYJ101-107, SYJ202 (n ≤ 3), SYJ203 (n ≤ 2),
SYJ204 (n ≤ 6), SYJ205 (n ≤ 10), SYJ206 (n ≤ 2), SYN041, 044, 045, 390,
391, 915, 978. Not proved: SYJ201 (de Bruijn) from $n = 1$, SYJ207-212,
the larger instances of the other families.

*ILTP v1.1.2 first order, a sample.* 200 problems drawn from the 681 with
status Theorem or Non-Theorem (not "Problem negated"): the first 200 by
md5 of the path (`benchi/lists/iltp-fo-sample.list`), same setup, 4 jobs
under load about 18 on 14 cores (timings unreliable, proofs near 10 s may
be lost):

#table(
  columns: 5,
  [*status*], [*problems*], [*proved*], [*no proof (bound 20)*], [*timeout*],
  [Theorem], [171], [108], [0], [63],
  [Non-Theorem], [29], [0], [20], [9],
)

No Non-Theorem proved. Proved by domain: SYN 40, SYJ 26, GEJ 20, KRS 8,
SET 6, ALG 2, PUZ 2, AGT, MGT, NLP, NUM 1 each. First-order
certificates are not checked (no checker).

*Comparison with nanoCoP-i.* Otten publishes first-order figures only:
on the 2550 first-order problems of ILTP v1.1.2, nanoCoP-i 1.0 proves 605
(complete search) and 700 (`[cut,comp(6)]`) in 10 s (ARQNL 2016, Table 2,
3.4 GHz Xeon, ECLiPSe Prolog 5.10), nanoCoP-i 2.0 proves 839 in 100 s
(TABLEAUX 2021, Table 4). No propositional figures are given; the sample above has only
Theorem and Non-Theorem problems while Otten counts all 2550 (most are
Open), so the proportions are not comparable. Running
nanoCoP-i 2.0 here was not done (the run was refused by the session's
permission rules), so no measured comparison on the same machine exists.

= What is left

- Speed: an extension costs about 1 ms (solving prefix equations about
  0.1 ms of it); SYJ201+1.001 is not proved in 100 s.
- Lemmata (nanoCoP-i has them); they would need a lemma step in `icheck`
  or the copying of the lemma's proof.
- A checker for first-order certificates (term instances, domain
  condition).
- Termination of the string solver in general.
