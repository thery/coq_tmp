#set document(title: "nano: a non-clausal connection prover in λProlog")
#set page(paper: "a4", margin: 2.2cm, numbering: "1")
#set text(size: 10.5pt, lang: "en", region: "gb")
#set heading(numbering: "1.1")
#show raw.where(block: true): block.with(fill: luma(245), inset: 6pt, radius: 3pt, width: 100%)

#align(center)[
  #text(size: 16pt, weight: "bold")[nano: a non-clausal connection prover in λProlog]
  #v(2pt)
  `meson/nano` (branch `meson-nano`)
]

This document describes `nano.elpi`, a classical first-order prover
after Otten's nanoCoP, written in λProlog and run with the standalone Elpi
interpreter (Elpi 3.7.1). It explains how each part of nanoCoP is
expressed with the features of λProlog rather than with the devices of
Prolog, gives the certificate format, the test results, and what is left.

= The calculus

nanoCoP implements Otten's non-clausal connection calculus (J. Otten,
"A Non-clausal Connection Calculus", TABLEAUX 2011; "nanoCoP: A
Non-clausal Connection Prover", IJCAR 2016; "The nanoCoP 2.0 Connection
Provers for Classical, Intuitionistic and Modal Logics", TABLEAUX 2021).

A formula is valid when every path through its matrix contains a
connection: two literals with the same atom (after unification) and
opposite polarities. In the positive representation, the matrix of a
signed formula $F^0$ (the goal) is a nested set of clauses; here, as in
`MesonNC.v` (branch `meson-sound`), it is read on the formula tree
itself:

- an *α node* ($A or B$ at polarity 0, $A and B$ at polarity 1,
  $A -> B$ at polarity 0) is a matrix of two clauses: a path goes through
  both children;
- a *β node* ($A and B$ at 0, $A or B$ at 1, $A -> B$ at 1) is a clause
  of two elements: a path goes through one child;
- a *γ node* ($forall$ at 1, $exists$ at 0) stands for all its copies
  (instances), α-related; a *δ node* ($forall$ at 0, $exists$ at 1) is
  Skolemized.

The rules act on a clause to prove under an *active path*:

- *start*: prove the root with the empty path;
- *decomposition*: an element that is a matrix is proved by one of its
  clauses (α node: one child; γ node: one copy); a clause by all its
  elements (β node: both children);
- *reduction*: a literal is closed by a complementary literal of the path;
- *extension*: a literal $x$ is connected to a complementary literal $y$
  of the matrix; the *β-clause* of $y$ (what still has to be proved) is
  then proved with $x$ added to the path. On the tree it is the list of
  the siblings, at the β nodes on the route from the root to $y$, of the
  side of $y$, except at the β nodes where the path already went to that
  side; at each γ node on the route, $y$ is taken in a copy already in
  use or in a new copy (nanoCoP's extension clause).

Regularity (no literal twice on the path) and iterative deepening on the
path length complete the search.

= Propositional part

== nanoCoP's Prolog approach

nanoCoP turns the formula into an indexed nested matrix and stores, for
every literal, a fact with its β-clause; the search predicate carries the
path as a list argument, and the iterative deepening is driven by a flag
asserted when the path bound is reached. (The structure was read in
M. Färber's OCaml port of nanoCoP in HOL Light, `thecops.ml`: a database
of literals with their β-clauses, `prove_ec` for the extension clause,
regularity, lemmata and optional cuts.)

== The λProlog version

The matrix is a tree type; the uniform notation of Smullyan gives the
shape of each signed formula, and the constructor (`alpha` or `beta`) is
passed as data:

```
type alpha, beta tree -> tree -> tree. % α: both children on a path; β: one
shape p0 (and A B) (s-two beta p0 A p0 B).
shape p1 (and A B) (s-two alpha p1 A p1 B).
shape p1 (imp A B) (s-two beta p0 A p1 B).
shape P (iff A B) S :- shape P (and (imp A B) (imp B A)) S.
shape P (neg A) (s-one Q A) :- flip P Q.
```

A node to prove carries its position (the directions from the root,
innermost first). The search context (the matrix, the bound, the path)
is a set of hypothetical facts added with `=>`, so it is retracted by
backtracking, with no `assert` or `retract`:

```
prove D (at Q (beta A B)) (c-beta CA CB) :-
  prove D (at [left|Q] A) CA, prove D (at [right|Q] B) CB.
prove D (at Q (alpha A _)) (c-alpha left C) :- prove D (at [left|Q] A) C.
prove _ (at _ (lit P A)) (c-red P' A) :- flip P P', on-path _ P' A.
prove D (at Q (lit P A)) C :-
  limit N, D < N, regular P A, flip P P', literal P' B Ws0, inst B Xs A,
  inst Ws0 Xs Ws, E is D + 1, on-path Q P A => place E [] Ws P' A [] C.
```

*The literal index.* Like nanoCoP's database of literals, the facts
`literal P A Ws` list every literal of the matrix once, computed before
the search: its polarity, its atom and its *ways*, the nodes from the
root down to it (for a β node, the child taken and the other child).
They are added to the context with `=>`, so an extension tries the
literals of the right polarity without walking the tree. `place`
follows the ways, collects the β nodes met (`fork`), then computes the
β-clause and proves it:

```
place D Q [] P A Fs (c-ext R P A Cs) :-
  beta-clause Fs Ns, route Q [] R, prove-all D Ns Cs.
place D Q [w-beta I U|Ws] P A Fs C :-
  other I J, place D [I|Q] Ws P A [fork Q I (at [J|Q] U)|Fs] C.

beta-clause [fork Q D _|Fs] Ns :- chosen Q D, beta-clause Fs Ns.
beta-clause [fork Q _ S|Fs] [S|Ns] :- not (chosen Q _), beta-clause Fs Ns.
chosen Q D :- on-path P _ _, below P [D|Q], !.
```

The β-clause itself depends on the path, so it is computed at each
extension from the positions of the path literals. When the path took
the other side of a β node, no clause of `beta-clause` applies and the
extension fails ($y$ is β-related to the path).

*Iterative deepening.* nanoCoP raises the bound only when a flag,
asserted when an extension was refused by the bound, is set. Without
`assert`, the same question is asked by a second search, `hit`, in which
reaching the bound counts as success (the hypothetical fact `probe`):

```
deepen N T C :- limit N => prove 0 (at [] T) C.
deepen N T C :-
  max-limit M, N < M, hit N T, N1 is N + 1, deepen N1 T C.
hit N T :- limit N => probe => prove 0 (at [] T) _, !.
prove D (at _ (lit _ _)) c-bound :- probe, limit D.
```

If `hit` fails, no proof exists at any bound: a proof with a longer path,
cut at length $N$, would be a successful probe. This test is stronger
than nanoCoP's flag, at the price of the second search.

*Relation to nanoCoP.* nanoCoP 2.0 (`nanocop20_swi.pl`) asserts every
literal of the matrix as a fact `lit(Lit,ClaB,Cla,Grnd)` with its
β-clause and its clause (`assert_matrix`, lines 159-165), so that
Prolog's first-argument indexing on the literal finds the complementary
literals (line 67); it asserts `pathlim` when the bound cuts an
extension (line 69) and deepens only if `pathlim` was set (line 42).
Here the facts `literal P A Ws` play the part of `lit/4`, added with `=>`
rather than `assert`. Elpi indexes them on their first argument, the
polarity only: the atom is under the binders of the γ variables, so the
predicate symbol is not used for indexing, and each extension tries
every literal of the right polarity (the unification of the atom, done
first, rejects the others cheaply). The β-clause is not stored: it
depends on the path (which β nodes it already chose), so `place`
computes it, where nanoCoP stores the β-clause relative to the clause
and adjusts it in `prove_ec`. The flag has no counterpart, as a
hypothetical fact disappears on backtracking; the probe search replaces
it. nanoCoP also never bounds extensions into ground clauses; on
propositional problems this was tried here and was slower (§5).


= First-order part

== nanoCoP's Prolog approach

nanoCoP Skolemizes in a preprocessing step, with Skolem terms built from
counters; each clause carries its free variables, the extension copies
the extension clause with `copy_term`, and copies are numbered (the
instance $K$ in the index `I^K` of a clause, TABLEAUX 2021, §3.6).
Connections use unification with occurs check (TABLEAUX 2021, §4: the
provers need a Prolog with a global occurs check).

== The λProlog version

*Binders and application for copies.* Formulas are in higher-order
abstract syntax (`all x\ P x`); a γ node of the tree keeps the binder,
and a copy is the application of the body to a new unification
variable. No `copy_term`:

```
type gamma (ind -> tree) -> tree.
prove D (at Q (gamma B)) (c-gamma X C) :-
  pi k\ copy-of Q k X => prove D (at [inst k X|Q] (B X)) C.
```

*`pi` for copy names.* A copy is named by a fresh constant `k`; its
scope is exactly the subproof that may use it, and the fact
`copy-of Q k X` records it there.

*The index under binders.* In the index, the atom and the ways of a
literal are abstracted over the γ variables above it (`ab (x\ ..)`, built
with `pi` while the tree is read). An extension first applies the atom
alone to new variables and unifies it, then applies the ways to the same
variables; so a failing connection costs one small substitution, where
nanoCoP calls `copy_term`. At each γ node on the way, the literal is in
a copy in scope (its instance is unified with the variable) or in a new
one:

```
inst (done A) [] A.
inst (ab T) [X|Xs] A :- inst (T X) Xs A.
leaf (gamma B) Ws0 P (ab A) (ab Ws) :-
  pi x\ leaf (B x) [w-gamma x|Ws0] P (A x) (Ws x).
place D Q [w-gamma X|Ws] P A Fs C :-
  copy-of Q K X, place D [inst K X|Q] Ws P A Fs C.
place D Q [w-gamma X|Ws] P A Fs C :-
  pi k\ copy-of Q k X => place D [inst k X|Q] Ws P A Fs C.
```

Elpi checks that no copy name leaves its scope: certificates name copies
by their instances (`go-inst X`), not by `k`.

*`pi` for Skolem symbols.* The δ nodes are counted, one Skolem symbol
per δ node is introduced with `pi` before the search, and the translation
applies it to the γ variables above the node. The certificate binds the
symbols, so it can be returned out of their scope:

```
skolemize N Ss F (c-sko C) :-
  N > 0, M is N - 1, pi s\ skolemize M [s|Ss] F (C s).
tree-of-shape Ss Xs (s-gamma P B) (gamma T) Ss' :-
  pi x\ tree-of Ss [x|Xs] P (B x) (T x) Ss'.
tree-of-shape [K|Ss] Xs (s-delta P B) T Ss' :-
  tree-of Ss Xs P (B (K Xs)) T Ss'.
```

*Unification.* Connections are plain unification `A = B`. Elpi's
unification has the occurs check, which rejects `X = s [.., X, ..]`:
this is the quantifier condition of the Skolemized calculus, with no
explicit `unify_with_occurs_check`.

*What scoping does not do.* Introducing an eigenvariable with `pi` when
the search meets its δ node would make Elpi's scoping forbid it in the
instances of every γ variable created earlier, including those of
unrelated branches. On $(exists x forall y. P x y) -> forall y exists x. P x y$
that search fails in both orders, while the Skolemized one succeeds:
scoping is a linear order, Skolem dependencies form a tree. Hence the
Skolem symbols are introduced before the search, and the condition is
left to the occurs check.

*Constraints.* None are used: no check here had to be postponed. They
would serve in the intuitionistic version (@intuitionistic).

*Prolog devices left.* `not` (atoms, β-clause, regularity), `==` (the
regularity test, as in leanCoP), one cut (`chosen`: the first path
literal below a β node gives the side).

= Certificates

*nanoCoP has no certificate meant for checking.* nanoCoP 2.0 returns "a
very compact (and hardly readable) non-clausal connection proof" in the
last argument of its `prove` predicate: nested lists of clauses written
`(I^K)^L:C`, where $I$ is the index of the clause $C$, $K$ its instance
(copy number) and $L$ the substituted term (and prefix) variables, with
the connected literals marked; "a detailed and more readable
non-clausal connection proof is reconstructed in a separate module"
(Otten, TABLEAUX 2021, §3.6). The paper describes no tool that checks
this output. The OCaml port in HOL Light (Färber, `thecops.ml`) instead
reconstructs a HOL Light theorem from its own proof tree (lemma,
reduction, decomposition, extension), so there the kernel checks it.

*The format here is our addition*, meant to be checked later by a
checker in Rocq, such as meson's `icheck`. `nano F C` returns a
derivation; each extension records the route to the connected literal
and the proofs of its β-clause:

```
type c-sko (sk -> cert) -> cert.      % a fresh Skolem symbol
type c-axiom cert.                    % the empty clause
type c-beta cert -> cert -> cert.     % both elements of a clause
type c-alpha dir -> cert -> cert.     % one clause of a matrix
type c-gamma ind -> cert -> cert.     % one copy of a γ node
type c-red pol -> form -> cert.       % reduction with this path literal
type c-bound cert.                    % the bound was hit (probe only)
type c-ext list step -> pol -> form -> list cert -> cert.  % extension
```

For Pelletier 18, $exists y forall x. f y -> f x$:

```
c-sko c0 \
 c-gamma (c0 [X0 c0])
  (c-alpha left (c-ext [go-inst (X0 c0), go-right] p0 (f (c0 [X0 c0])) []))
```

The decomposition takes the copy $y := s(y')$, where $y'$ is the
instance of a second copy, reached by the extension. Nothing checks
certificates yet.

*Cost of the certificate.* Measured on Pelletier 1-46 without 43
(45 problems), 5 runs each, interleaved, median per problem, then summed:
(1) the prover as it is, certificate kept; (2) the same, called with `_`
for the certificate; (3) a throwaway copy with the certificate argument
removed (not committed). Version with the literal index (d0aa582), load
8 to 15 on 14 cores:

#table(
  columns: 5,
  [*problems*], [*(1) kept*], [*(2) `_`*], [*(3) none*], [*(1) vs (3)*],
  [Pelletier 1-17], [0.049 s], [0.061 s], [0.047 s], [+6 %],
  [Pelletier 18-46], [58.00 s], [58.40 s], [56.29 s], [+3 %],
  [of which p38], [43.6 s], [43.4 s], [42.3 s], [+3 %],
  [of which p34], [13.98 s], [14.61 s], [13.62 s], [+3 %],
  [total], [58.05 s], [58.46 s], [56.34 s], [+3 %],
)

Passing `_` saves nothing: Elpi builds the term anyway. The overhead is
now within the spread of the runs (p38: 39-51 s with the certificate,
36-44 s without). Before the index (ef38c01, load 3 to 4) it was 11 %
(53.8 s against 48.3 s; p38 41-47 s against 33-39 s). Why the share
fell with the index was not measured; the two runs also differ in load. One
version, with the certificate, is kept.



= Tests and results

`problems.elpi` holds Pelletier's problems 1-46 (JAR 1986) and 12
invalid formulas (5 propositional, 7 first-order); `test.sh` runs each
one in its own Elpi process (`nice`, 8 GB, 60 s by default). Times are
for the search alone, on a machine with load 10 to 15 (14 cores), so they
are inflated.

#table(
  columns: 3,
  [*problems*], [*result*], [*time*],
  [Pelletier 1-17], [17/17], [0.05 s together],
  [Pelletier 18-46], [28/29 (all but 43)], [61 s together; p38 46 s, p34 15 s, others < 0.3 s],
  [invalid (12)], [all rejected within the bound 20], [x11 0.34 s, others < 0.02 s],
)

No wrong answer. Pelletier 43 is not solved within 10 minutes. With the
index, the bounds 1 and 2 are exhausted in about 2 minutes (before, the
search was still at 2 after 60 s); the search at bound 3 does not end in
the remaining 8 minutes. Its hypothesis
$forall x y. Q x y <-> forall z. (F z x <-> F z y)$, read with
`iff` as two implications, holds eight $F$ literals under two or three
γ nodes; most pairs of them unify, and at each γ node an extension may
take a copy in use or a new one. No proof has a path of length 2 or
less, and a proof needs several copies of the hypothesis, so the
complete search (no restricted backtracking, no lemmata) is too large
at bound 3.

Comparison with the `meson` tactic (`../README.md`, `../BENCH.md`):
`meson` proves Pelletier 1-17 with a checked proof (about 0.4 s for the
family, Rocq included); its level 2 lists Pelletier 18-46 as out of
scope (quantifier reasoning). `nano` only searches: its certificates are
not checked.

*Propositional TPTP problems.* Run with the harness of the branch
`meson-nanobench` (TPTP v10.0.1, 10 s per problem, 4 jobs, machine
loaded), against nanoCoP 2.0 (SWI-Prolog, same lists and limit, CNF
problems given to nanoCoP as FOF):

#table(
  columns: 4,
  [*problems*], [*nano, ef38c01*], [*nano, now*], [*nanoCoP 2.0*],
  [CNF, 37 unsatisfiable], [29 proved], [29 proved], [31 proved],
  [CNF, 8 satisfiable], [1 rejected], [5 rejected], [6 rejected],
  [FOF, 24 theorems], [23 proved], [23 proved], [23 proved],
  [FOF, 2 countersatisfiable], [2 rejected], [2 rejected], [2 rejected],
)

The gain on satisfiable problems comes from the probe (§2.2): before
it, the bound was raised up to 20 whatever happened. nanoCoP never
bounds extensions into ground clauses, so on a propositional problem a
single search ends by regularity. Doing the same here (one unbounded
search when the matrix has no γ node) was tried and is worse: 3
satisfiable problems rejected and 26 unsatisfiable ones proved, as the
search goes deep before it goes wide.


= What is left

- Speed: the index is not split by predicate symbol (Elpi indexes the
  facts on the polarity only), and the β-clause is recomputed from the
  path at each extension.
- Lemmata, restricted backtracking (incomplete), equality.
- A checker of the certificates.

= Intuitionistic logic (nanoCoP-i) <intuitionistic>

Not implemented. nanoCoP-i (Otten, ARQNL 2016; TABLEAUX 2021) keeps the
matrix, the rules and the copies, and adds a prefix to every literal; a
connection must also unify the prefixes. Here:

- prefixes would be computed by the translation like the Skolem terms.
  Prefix variables are bound together with the γ variables, so a copy
  instantiates both by the same application; prefix constants are
  Skolemized like δ nodes (Otten 2005, $sigma_<$-Skolemization);
- prefix unification is T-string unification (Otten and Kreitz 1996),
  with several most general unifiers: not Elpi's unification, so a
  nondeterministic predicate on lists of prefix symbols;
- the domain condition (Otten 2005, Lemma 1) ties the term substitution
  to the prefix substitution: scoping cannot express it, it is an
  explicit check;
- both checks may wait until their variables are bound: suspended prefix
  equations and domain checks, resumed when a variable gets bound, are
  the natural use of Elpi's constraints (`declare_constraint`);
- certificates would add the prefix substitution, for a conversion to
  sequent proofs (Schmitt and Kreitz, see `../LITERATURE.md`).
