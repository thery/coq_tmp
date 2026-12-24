#set document(title: "nanoi: nanoCoP-i 2.0 in λProlog")
#set page(paper: "a4", margin: 2.2cm, numbering: "1")
#set text(size: 10.5pt, lang: "en", region: "gb")
#set heading(numbering: "1.1")
#show raw.where(block: true): block.with(fill: luma(245), inset: 6pt, radius: 3pt, width: 100%)

#align(center)[
  #text(size: 16pt, weight: "bold")[nanoi: nanoCoP-i 2.0 in λProlog]
  #v(2pt)
  `meson/nano` (branch `meson-nanoi`)
]

`nanoi.elpi` is a port of Otten's nanoCoP-i 2.0, a non-clausal connection
prover for intuitionistic first-order logic, to λProlog, run with the
standalone Elpi interpreter (Elpi 3.7.1). The port is meant to be
*faithful*: the same matrix, the same proof steps in the same order, the
same strategy schedule, the same pruning and the same prefix unification.
It is not a transliteration: the Prolog devices are replaced by λProlog
and Elpi ones (binders, `==>`, clause indexing, safes). Faithfulness is
measured, not claimed: on the problems below the extension and reduction
steps of both provers are counted, and on two problems the full
sequences of steps are compared (@results).

The propositional certificates are translated into certificates of the
Rocq checker `icheck` (`MesonIConn.v`, branch `meson-sound`) and checked
by Rocq.

Source read: `nanocopi20_swi.pl` and `nanocopi.sh` (nanoCoP-i 2.0,
#link("http://www.leancop.de/nanocop-i/")[leancop.de/nanocop-i], GPL); no
code was copied.

= The calculus

nanoCoP-i implements Otten's intuitionistic non-clausal connection
calculus (J. Otten, "Non-clausal Connection-based Theorem Proving in
Intuitionistic First-Order Logic", ARQNL 2016, CEUR-WS 1770; "The nanoCoP
2.0 Connection Provers for Classical, Intuitionistic and Modal Logics",
TABLEAUX 2021). It is the classical non-clausal calculus (start,
reduction, extension with e-clauses, decomposition) with one more
condition: in each connection the two literals have unifiable *prefixes*.

A prefix is a string of prefix constants and prefix variables; it names a
world of a Kripke model (ARQNL 2016, Table 1):

#table(
  columns: 2,
  [*node*], [*its children's prefix*],
  [$(A -> B)^0$, $(not A)^0$, $(forall x. A)^0$], [$p a$, $a$ a new constant],
  [$(A -> B)^1$, $(not A)^1$, $(forall x. A)^1$], [$p V$, $V$ a new variable],
)

A connection between $A^1$ with prefix $p$ and $A^0$ with prefix $q$
needs $p W = q$ for a new variable $W$: the literals have no own symbol.
The prefix equations are solved once the proof is complete, by T-string
unification (Otten and Kreitz's rules R1-R10, ARQNL 2016, Fig. 4),
together with the *domain condition*: a term variable whose node has
prefix $p$ may only be bound to a term whose Skolem terms have prefixes
that are initial parts of $p$ (Otten, TABLEAUX 2005, Lemma 1).

= nanoCoP-i 2.0

*Matrix* (`bmatrix`). An α node (and$""^1$, or$""^0$, imp$""^0$) gives the
clauses of both children, the child with fewer paths first; a β node one
clause with the elements of both children, fewer paths first. A child of
a β node that is one clause without variables is spliced in; any other
child is a nested matrix. Each clause lists the variables bound since the
clause above it. ¬ is native (one child); ↔ is a conjunction of two
implications.

*Database* (`assert_clauses`). Each literal is asserted as `lit/4` with
the way down to it: at each level the clause, its other elements and the
nested matrix entered.

*Search* (`prove`). Start with a positive clause (or, with `conj`, a
clause of the conclusion; with `scut`, the first one only). For each
literal of a clause: regularity, then lemma, reduction, extension. An
extension takes a literal of the database; if its clause has variables,
the path must be shorter than the limit, otherwise a flag is set and the
extension fails. `prove_ec` builds the e-clause: while the path has
entered the nested matrix of the latest copy of a clause, that copy is
reused and the walk goes down; then a new copy is made. Each connection is
only checked (`\+ \+ prefix_unify`); the equations and domains are
returned in two lists (`PreS`, `VarS`) and solved after the proof:

```
prove(Cla1,Mat,[],[I^0],PathLim,[],PreS,VarS,Set,Proof),
append(VarS,VS,VarS1), domain_cond(VarS1), prefix_unify(PreS).
```

*Strategy.* With `cut`, a literal closed once is not reopened
(restricted backtracking). Iterative deepening on the path limit; with
`comp(N)`, a complete search from limit 1 once the limit reaches $N$.
`nanocopi.sh` runs twelve settings in turn, each with a share of the time
limit $T$ (`TLIMIT = share·T/111+1` CPU seconds):

#table(
  columns: 4,
  [*stage*], [*settings*], [*share*], [*complete*],
  [1], [`cut, comp(6)`], [15], [yes],
  [2], [`scut`], [10], [no],
  [3], [`scut, cut`], [5], [no],
  [4], [`noeq, scut`], [5], [no],
  [5], [`reo(20), conj, cut`], [10], [no],
  [6], [`reo(22), conj, cut`], [10], [no],
  [7], [`reo(33), conj, scut, cut`], [10], [no],
  [8], [`reo(2), cut`], [10], [no],
  [9], [`reo(5), cut`], [10], [no],
  [10], [`reo(6), scut`], [5], [no],
  [11], [`noeq, reo(64), cut`], [5], [no],
  [12], [(none)], [99], [yes],
)

`reo(I)` reorders every matrix pseudo-randomly (`mreord`); `noeq` drops
the equality axioms; `conj` splits $A => C$ into the matrices of $C$ and
$A$.

= The λProlog version

== Matrix

Clauses bind their variables with λProlog binders; a copy is an
application to new variables, as in `nano.elpi`:

```
type lit pol -> form -> pstr -> pos -> elem.  % A^P, its prefix and position
type mat pos -> list clause -> elem.          % a nested matrix
type cla pos -> body -> clause.               % a clause and its position
type bx pstr -> (ind -> body) -> body.        % a term variable, its prefix
type bv pos -> (pre -> body) -> body.         % a prefix variable, its node
type bd list elem -> body.                    % the elements
```

A prefix constant and a Skolem term are named by the position of their
node with the variables in scope (Otten's `I^FreeV`). Two clauses of
`matrix`:

```
matrix Vs Q p0 (imp A B) Pre N M :- !,
  alpha Vs Q p1 A p0 B {std.append Pre [pc Q Vs]} N M.
matrix Vs Q p1 (imp A B) Pre N [cla Q (bv Q v\ bd (Es v))] :-
  pi v\ beta [pv Q v|Vs] Q p0 A p1 B {std.append Pre [v]} N (Es v).
```

== Database, copies, path

The database is a list of clauses `literal P K X` given to the search with
`==>`. `X` is the literal's way, abstracted over the variables of all the
clauses on it (`ax`, `av` binders); a database copy is `fresh X`, an
application to new variables. `K` is the predicate symbol: Elpi indexes
the first two arguments, as SWI-Prolog indexes the literal of `lit/4`.

Clause copies (Otten's `I^K`) are eigenvariables `pi k\`; the facts
`on-clause I K` (`PI`), `entered J K` (`PI`, nested matrices) and
`instance Parent I K Vs` (`MI`, the latest copy of a clause and its
variables) are added with `==>`, as are the path (`on-path`) and the lemmas
(`lemma`). The extension:

```
close B P A Pre Q (c-ext Q Q' (cc I Vs Ds Cs) E Way) :-
  literal {flip P} {key A} X, fresh X (entry A Pre' Q' L G), within B G B',
  check P Pre Pre', e-clause root L Parent I Vs Ds Es, equation P Pre Pre' E,
  way L Way,
  pi k\ on-path P A Pre Q ==> on-clause I k ==> instance Parent I k Vs ==>
        prove B' k Es Cs.
```

`within` is the path-limit test: `B` is the number of extensions left, a
unary number (`z`, `s`), so that no arithmetic runs in the search loop.
A ground clause is not limited; otherwise, at zero, the flag is set in a
*safe* (Elpi's store that survives backtracking) and the extension fails.

== Prefix unification

`tunify` is Otten's `tunify`, rule for rule; `prefix-unify S W T` flattens
the bound variables and solves $S W = T$. `check` is his
`\+ \+ prefix_unify`. The equations and the domains are not threaded
through the search: the certificate holds them (`c-red`, `c-ext` carry the
equation, each clause certificate its domains), and `solve` collects them
in Otten's `PreS` and `VarS` order once the proof is found:

```
start M C :-
  path-limit B, start-clause M (cla I Bd), open Bd Vs Ds Es,
  C = c-start (cc I Vs Ds Cs),
  (pi k\ on-clause I k ==> instance root I k Vs ==> prove B k Es Cs), solve C.
```

The first version of nanoi solved prefix equations eagerly, with a
complete string solver, because R1-R10 fail on $[a, V, b] = [W, b]$
(which has the solution $W = a V$). The faithful port does not need it:
the prefix variables stay unbound until `solve`, as in nanoCoP-i, and such
equations do not arise; this is checked on the problems below, which give
the same steps and the same result as nanoCoP-i. `tunify-test.elpi`
compares the number of solutions of `tunify` on ten equations with the
numbers SWI-Prolog gives for Otten's code, the case above included (0
solutions).

== Prolog devices and their Elpi replacements

#table(
  columns: 2,
  [*nanoCoP-i (Prolog)*], [*nanoi (λProlog / Elpi)*],
  [`copy_term`, database retrieval for copies], [binders, copy = application to new variables],
  [`lit/4` asserted, first-argument indexing], [`literal P K X` given with `==>`, `:index(1 1)` on polarity and predicate symbol],
  [clause indices and instance numbers `I^K`], [eigenvariables `pi k\`],
  [`PI`, `MI` lists searched with `member`], [facts `on-clause`, `entered`, `instance` given with `==>`],
  [`Path`, `Lem` arguments], [facts `on-path`, `lemma` given with `==>`],
  [`assert(pathlim)`, `retract`], [a safe opened per path limit],
  [`length(Path,N), N < PathLim`], [a unary counter of extensions left],
  [`PreS`, `VarS` returned by every call], [held by the certificate, collected by `solve`],
  [`member(cut,Set) -> !`], [a clause with `setting cut, !` and a second clause without],
  [`Set` argument], [facts `setting S` given with `==>`],
  [`findall` of the matrix clauses], [`std.findall` once, to build the database],
  [`unify_with_occurs_check`], [Elpi's unification (occurs check)],
)

Prolog devices kept: cuts (restricted backtracking, committed choices),
`==` (regularity, lemmas), `var` in `tunify`, `not`.

== Deviations, each with its reason

- *Equations in the certificate, not a constraint store.* An earlier
  version kept them in Elpi's CHR store; on SYJ204+1.007 the search took
  0.33 s with the store, 0.056 s without. The certificate keeps them in
  the same order as `PreS`/`VarS`.
- *Path counts are floats.* `bmatrix` orders children by their number of
  paths, unbounded integers in Prolog; Elpi's integers have 63 bits and
  overflowed on SYJ202+1.005, which changed the order: 25226 extensions
  against Otten's 6354. With floats both search the same.
- *Lemma facts carry no certificate.* Storing the closing certificate (a
  term with unbound variables) in each `lemma` fact made SYJ202+1.005 run
  out of 60 s (1.1 s without), for the same steps. The certificate of a lemma
  records only its prefix; `toicheck` finds the earlier literal.
- *The database key.* Without the predicate symbol as second argument,
  every extension tried all literals of the right polarity: SYJ205+1.013
  took 2.2 s, 0.30 s with the key (same steps).
- *`bound N`* in the context stops the deepening at $N$; only the tests
  use it, since nanoCoP-i does not stop on non-theorems.
- *⊤ and ⊥ in formulas* (`problems-i.elpi`): ⊤$""^0$ and ⊥$""^1$ give an
  empty clause, ⊥$""^0$ and ⊤$""^1$ an empty matrix. nanoCoP-i has no
  ⊤/⊥; for TPTP input the translator writes `$true` and `$false` as Otten
  does (`true___ => true___`, `false___ & ~false___`).
- *Prefix variables carry the position of their node* (`pv pos pre`), for
  the translation to `icheck`.

= Certificates

```
type cc pos -> list val -> list (pair ind pstr) -> list cert -> clause-cert.
type eqn pstr -> pre -> pstr -> eqn.      % S·W = T, S of polarity 1
type c-start clause-cert -> cert.
type c-mat pos -> clause-cert -> cert.    % decomposition: the clause taken
type c-lem pos -> pstr -> cert.           % lemma: the literal's prefix
type c-red pos -> pos -> eqn -> cert.     % reduction: the path literal
type c-ext pos -> pos -> clause-cert -> eqn -> list val -> cert.
  % extension: the literal, the e-clause, the variables of the way
```

== Translation to `icheck`

`icheck` (`MesonIConn.v`, propositional, soundness theorem for finite
Kripke models) walks the formula tree: one child at an α node, both at a
β node, a connection `IConn v y sy ts` at a literal. Positions are lists
of booleans, root first; a prefix constant is the position of its node; an
instance gives ground values to the prefix variables in a substitution
keyed by positions. `toicheck.elpi` makes this walk from a nanoi
certificate, after `solve` has bound the prefix variables:

- from a matrix to the clause taken: `IAlpha` at α nodes, and
  `IBeta v T ITrue` at a ¬ of polarity 1 (`icheck`'s ¬ is $A -> bot$);
- in a clause: an element with its certificate, `IBeta` at β nodes (the
  value of the variable of an implication of polarity 1), `ITrue` at ⊤$""^0$
  and ⊥$""^1$, and at an α node of a spliced clause the child that proves;
- own symbols: nanoCoP-i's literals have none, `icheck`'s have. For
  $S W = T$, the literal of polarity 1 gets the value $W c$, $c$ the
  constant (position) of the other one;
- an extension: `ts` proves `icheck`'s `isibs`, the other child at each β
  node on the way to `y` unless a path literal lies below with the same
  ground prefix; each is converted from the e-clause's certificates;
- a reduction: `y` is the path literal with the same ground prefix and
  the complementary atom, and `isibs` is empty;
- a lemma: `icheck` has a lemma rule (`MesonIConn.v`): `IConnL` proves a
  literal off the path and gives the fact "its atom has the opposite
  value in the world of its prefix" to the elements after it, and `ILem`
  closes a literal by a fact. A first pass (`mark`) walks nanoi's lemma
  scopes and marks the literals that a lemma reuses; those are proved by
  `IConnL` (by `IConn` if their proof needs them on the path: no case on
  the 18 tests and the 21 sample proofs; it happens on random formulas,
  see below), and each lemma use becomes
  `ILem`, or, when no fact closes it (the reused literal comes after it in
  `icheck`'s order), the reused certificate converted at the current
  place. An extension literal that a fact closes is an `ILem` too, so the
  proof moves to the first place `icheck` meets: the reused literal is
  then closed by the fact of the lemma. One case on the 18 tests and the
  21 sample proofs (SYJ107+1.003: 9 `IConn`, 2 `IConnL`, 3 `ILem`, each
  literal proved once; before 24 December, 10 `IConn`, 3 `IConnL`, 2
  `ILem`, one literal proved twice; since the change of `icheck` below,
  6 `IConn`, 2 `IConnL`, 4 `ILem`, with one `IBetaF` and one `IBetaR`). A reduction to a
  literal proved off the path is an `ILem` too.

  Until 24 December two cases proved a literal twice, both forced by
  `icheck`'s fixed order: (a) the reused literal needs itself on the
  path, so it is proved by `IConn`, which gives no fact; (b) the lemma
  comes before the literal it reuses in `icheck`'s order (first child of
  a β node first, extension clause in the order of `isibs`). `icheck`
  now takes the order from the certificate and has a fact for (a)
  (MesonIConn.v; `icheck_sound` re-proved, closed under the global
  context): `IBetaR` proves the second child of a β node first, `INth i`
  the element `i` of the elements left of an extension clause, and
  `toicheck` follows nanoi's order (the first element of nanoi's clause
  below each node; the elements of an extension clause only when one of
  its literals is reused, the order costing a walk per node);
  `IBetaF` gives the second child of a β node the fact
  that the first child, a literal, is not realised (true when the path of
  the model takes the second child), and `IBetaS` the same with the
  children swapped, at the positions `rs` of `icheckp` where the path of
  the model prefers the second child. Those facts hold only in the other
  child, so the node gives the elements after it only the lemma facts of
  the child proved first. If two instances of a node would need `IBetaF`
  and `IBetaS`, `toicheck` makes the certificate again with no `IBetaS`
  (no case on the formulas below). `lemma-test.elpi`: 5 formulas, each
  literal proved once (nanoi steps = `icheck` steps: 4, 5, 12, 14, 12;
  the second was 5 and 6, the last three come from the random formulas
  below); Rocq accepts the 5. Duplicates (more `icheck` steps than nanoi
  steps) on 7042 valid random formulas (∧, ∨ over 5 atoms, three
  hypotheses and a goal of depth 4, seed 11): 34 before (16 of case (a),
  18 of case (b)), 0 after; Rocq accepts the 7042 certificates (1640
  `IBetaR`, 216 `INth`, 15 `IBetaF`, 1 `IBetaS`). None on the 4608
  reorderings of SYJ107+1.003, before and after (after, 2304 of them
  have fewer `icheck` steps than nanoi steps, 2 or 8, with an `IBetaF`
  and an `IBetaR`; Rocq accepts the 4608). On the 42 ILTP
  propositional problems nanoi proves, the `icheck` steps change only on
  SYJ107+1.002 (10 to 8), .003 (14 to 12) and .004 (26 to 18), and Rocq
  accepts the 42 (on the other problems `icheck` and nanoi count steps
  differently: SYJ204+1.006 has 127 `IConn` for 90 nanoi extensions and
  no lemma, before and after).

*Checked.* `icheck-test.elpi` prints a Rocq file for the 18 valid
propositional problems of `problems-i.elpi`; Rocq (`by vm_compute`)
accepts all of them, and rejects one with a constant changed.
`nanobench/rocqi.sh` does the same for proved ILTP problems (@results).

= Tests and results <results>

`problems-i.elpi`: 18 intuitionistic propositional theorems, 11
classical-only or invalid formulas, 10 first-order theorems and 7
first-order classical-only formulas. `./testi.sh`: all 46 as expected.

*Search fingerprint.* `steps` in `nanobench/benchi.elpi` (`elpi -I ../nano -I .
-exec steps FILE -- STAGE` in `nanobench`) counts, on a proved problem, the
literals the search tries to close and the extension candidates it takes
from the database. On the 21 proofs of the sample below the second count
is nanoCoP-i's extension count where we have it (SYJ202+1.005 6354,
SYJ204+1.011 4187, SYJ204+1.012 8295, SYJ205+1.020 1165). Both counts are
unchanged, on all 21, by the cleaning pass of 23 December.

*Same steps as nanoCoP-i.* (The counts below were measured again after the last
changes, one job.) Otten's prover was run with counters added
(extensions, reductions, final unifications) and with one setting at a
time. With setting 1 (`cut, comp(6)`), 20 s, on the 40 ILTP problems of
the sample below, every problem proved by both has the same three counts
in both: 20 problems, for example SYJ204+1.011 (4187 extensions), SYJ202+1.005
(6354 extensions, 1052 reductions). On SYJ203+1.003 nanoCoP-i needs 72272
extensions, 24458 reductions and 23920 final unifications; nanoi does not
finish in 20 s. SYJ204+1.015 (65681 extensions, 17.9 s) and SYJ205+1.020
(1165) are proved only by nanoi in 20 s; given 120 s, nanoCoP-i proves
SYJ205+1.020 with the same 1165 extensions. The sequence of steps (literal and path length of each
extension, each reduction) is identical on SYJ202+1.005 (7407 steps) and
on the first 111205 steps of SYJ203+1.003.

*The 40-problem sample* (`~/claudeExp/nanocop-run/iltp-prop-sample40.list`,
ILTP v1.1.2 propositional theorems), Otten's 12-stage schedule, $T = 10$ s
(stage limits as `nanocopi.sh`, CPU), 1 job, `nice -n 19`, 4 GB, on a
shared machine (load about 3 on 14 cores). Both prove 21:

#table(
  columns: 5,
  [*problem*], [*nanoCoP-i*], [*nanoi*], [*nanoi stage*], [*nanoi CPU (s)*],
  [SYJ104+1, SYJ107+1.002/.003, SYJ202+1.002/.004, SYJ203+1.002, SYJ204+1.006/.007, SYJ205+1.002/.012/.013/.014, SYJ206+1.001/.002/.003, SYN045+1, SYN390+1], [proved], [proved], [1], [≤ 0.30],
  [SYJ202+1.005], [proved], [proved], [1], [0.60],
  [SYJ204+1.011], [proved], [proved], [1], [1.20],
  [SYJ204+1.012], [proved], [proved], [1], [1.75],
  [SYJ203+1.003], [proved (22.8 s)], [timeout], [–], [–],
  [SYJ205+1.020], [timeout], [proved], [1], [0.72],
  [SYJ201+1.002/.005/.007/.015/.020, SYJ202+1.009, SYJ203+1.008/.010/.012/.020, SYJ204+1.015/.017/.018, SYJ206+1.005/.006/.010/.013/.017], [timeout], [timeout], [–], [–],
)

Of the 10 problems that only nanoCoP-i proved with the first version of
nanoi, 9 are now proved. The two differences are speed, not search:

- SYJ203+1.003: the same steps, but nanoi is slower. Setting 1 alone
  (24 December, medians of 5 runs on one E-core, see *Speed* below):
  nanoCoP-i 8.5 s CPU; nanoi 35.0 s before the fixes of that day, 27.9 s
  after; in an instrumented run the 23920 final unifications (`solve`)
  took about 22 of 26 s.
  (An earlier measure, one run, not pinned, gave 9.8 s against about 60 s.)
- SYJ205+1.020: nanoCoP-i finds the proof with the same 1165 extensions
  but spends 15 s CPU; most of it is printing the proof (more than 64 MB
  of output with the leanTPTP proof format of the run script).

On SYJ204+1.012 (8295 extensions, same steps) nanoi needed 1.75 s CPU, close
to the 2.35 s of stage 1: in an earlier run under load 15 it missed stage 1
and was proved at stage 12 (1.71 s since 24 December, *Speed* below).

*Rocq.* `nanobench/rocqi.sh` on the 21 proofs of the sample (23 December, after
the two fixes below; 4 GB per run, 1 job, load about 8): all 21
certificates are accepted by Rocq (`nanobench/results/nanoi-rocq-sample21.txt`).
Rerun after the cleaning pass (same day, load 8 to 10): again 21/21, with
the same Rocq files and times within 10 %.
Rerun on 24 December after the rewrite of the conversion (*Conversion*
below): the Rocq files are the same except SYJ107+1.003 (one literal no
longer proved twice), and Rocq accepts the 21 and the 18 tests.
After the change of `icheck` (trie path, order and facts from the
certificate, 18696604): Rocq accepts the 21, the 18 tests, the 42 ILTP
propositional problems nanoi proves and 7042 random formulas; the
certificates differ only on SYJ107+1.002, .003, .004 and SYJ206+1.003
(new constructors), Rocq times below (*The path, indexed*).
18 convert in at most 1.3 s and 82 MB and are checked in at most 4.6 s;
the three largest: SYJ204+1.011 conversion 7.4 s / 412 MB, Rocq 38 s /
1.2 GB; SYJ202+1.005 15 s / 787 MB, Rocq 59 s / 1.6 GB (3122
connections, 120 `ILem`); SYJ204+1.012 15 s / 923 MB, Rocq 87 s / 2.2 GB.
Before, 19 were accepted and 2 not produced: SYJ202+1.005 (120 lemma
uses, expanded since `icheck` had no lemma rule: out of 8 GB in 6
minutes) and SYJ205+1.020. What `icheck` proves: the formula is forced
in every finite Kripke model (`icheck_sound`), not yet a Rocq proof of
the Prop goal (that needs phase B2 of SOUNDNESS-PLAN.md). The conversion
times above are those of 23 December; for those of 24 December, after the
conversion no longer walks from the root, see *Conversion* below.

*Prefix terms are DAGs.* SYJ205+1.020 has no lemma, but its conversion
used 7.3 GB and more than 290 s while the search uses 20 MB. Cause,
measured: a prefix constant carries the values of the prefix variables in
scope (Otten's Skolem arguments), and those values hold constants that
carry values in turn: after the final unification a prefix is a DAG whose
tree size grows exponentially (conversion time ×4 for each step .012,
.014, .016 while the icheck certificate grows by 25 %). Elpi walks the
whole tree when it binds a variable to such a term (occurs check), when
`flat` builds lists of constants, and in `==`. The translation now makes
a ground copy of the certificate first (`gcert`: positions and ground
prefixes only, built without ever binding a variable to a constant) and
reads only that copy: SYJ205+1.012 / .014 / .016 / .020 convert in 0.04 /
0.07 / 0.13 / 0.20 s (was 1.2 / 4.7 / 18.5 / >290 s); .020 uses 31 MB and
is accepted by Rocq (1.7 s). Lemmas are found by the ground prefix (equal
ground prefixes is what `icheck` checks).

*Speed.* The search with certificate, stage 1 ([cut, comp(6)]), from the
formula to the solved certificate (no parsing), on the 21 problems of the
sample proved by nanoi (@results) and SYJ203+1.003: CPU seconds, median of 5 rounds,
each round running the three provers one after the other, pinned with
`taskset` on one E-core that no other job used, load below 10 at the start
of each problem, 24 December. nanoCoP-i is `prove2` of nanoCoP-i 2.0 on
SWI-Prolog 9.2.9, same settings (its timer has 1 ms resolution).
"Before" is 25997015, "after" 8e4f6a4f (search of fccc19d3); the step
counts and certificates are the same.

#table(
  columns: 5,
  [*problem*], [*nanoi before*], [*nanoi after*], [*nanoCoP-i*], [*after / nanoCoP-i*],
  [SYJ104+1], [0.0008], [0.0008], [0.001], [0.8],
  [SYJ107+1.002], [0.0017], [0.0017], [0.001], [1.7],
  [SYJ107+1.003], [0.0049], [0.0047], [0.002], [2.3],
  [SYJ202+1.002], [0.0024], [0.0023], [0.001], [2.3],
  [SYJ202+1.004], [0.0760], [0.0626], [0.058], [1.1],
  [SYJ202+1.005], [0.6128], [0.4731], [0.648], [0.7],
  [SYJ203+1.002], [0.0934], [0.0779], [0.027], [2.9],
  [SYJ203+1.003], [35.0095], [27.9239], [8.524], [3.3],
  [SYJ204+1.006], [0.0337], [0.0275], [0.012], [2.3],
  [SYJ204+1.007], [0.0782], [0.0575], [0.027], [2.1],
  [SYJ204+1.011], [1.2835], [0.9070], [0.545], [1.7],
  [SYJ204+1.012], [2.3945], [1.7147], [1.087], [1.6],
  [SYJ205+1.002], [0.0118], [0.0111], [0.008], [1.4],
  [SYJ205+1.012], [0.2324], [0.1972], [0.142], [1.4],
  [SYJ205+1.013], [0.2744], [0.2362], [0.165], [1.4],
  [SYJ205+1.014], [0.3254], [0.2733], [0.192], [1.4],
  [SYJ205+1.020], [0.7384], [0.6459], [0.435], [1.5],
  [SYJ206+1.001], [0.0008], [0.0007], [0.001], [0.7],
  [SYJ206+1.002], [0.0050], [0.0049], [0.002], [2.4],
  [SYJ206+1.003], [0.0420], [0.0368], [0.026], [1.4],
  [SYN045+1], [0.0026], [0.0020], [0.002], [1.0],
  [SYN390+1], [0.0008], [0.0007], [0.001], [0.7],
)

The ratio to nanoCoP-i is not one number: from 0.7 (SYJ202+1.005) to 3.3
(SYJ203+1.003) on the problems where nanoCoP-i takes at least 0.01 s. The earlier sentence "about
6 times slower" came from SYJ203+1.003 alone, one run, not pinned.

Causes found and fixed on 24 December (each checked by the same
certificates on the 46 tests and the 21 sample proofs, and the same step
counts at stages 2 to 11 on SYJ204+1.006, SYJ202+1.004, SYN045+1,
SYJ206+1.003 and SYJ205+1.012):

- `solve` built its lists of equations and domains with nested
  `std.append`; now one pass with accumulators.
- `flat` (prefix unification) built its output with the occurs check and
  `std.append`; now an accumulator and `:nooc` (its output is fresh).
- Clause instances were eigenvariables (`pi k`), so the variables of an
  instance were made under one binder per enclosing extension; Elpi 4.1.1's
  `var` and `same_var` cost time proportional to that depth (measured:
  `var` on a variable made under 300 binders is 12 times slower than at
  depth 0), and `tunify` calls them at each character. Instances are now
  numbered by their nesting (Otten's K = length(PI)).
- `fewer-first`, `shuffle` and `clauses` used `std.append` onto the rest
  of the matrix (the trap fixed in nano on branch nano-perf); now a local
  `:nooc` append.

Before that, removing arithmetic from the loop (unary limit), indexing the
database and keeping the lemma facts small had been needed.

What is left is the speed of the Elpi interpreter on the same code, not a
trap: Otten's `prefix_unify` of one equation ($[c]$ against $[c, X]$,
the common case of the checks during the search) takes 7.0 µs on SWI-Prolog
and nanoi's `prefix-unify` 22.9 µs (100000 calls; median of 5 runs each,
same E-core, 24 December); naive
reverse of 300 elements, 300 times, takes 1.0 s on SWI-Prolog and 12.2 s
on Elpi. On SYJ203+1.003 the final unifications are about 85 % of nanoi's
time (instrumented run: 22 of 26 s) and the same 23920 of them in both provers.

*Conversion.* The conversion to `icheck` (`toicheck.elpi`) was rewritten
on 24 December. Causes found: the formula was given to the context with
`==>`, and Elpi copies a term of the context at each use (a lookup of a
formula of 20000 nodes takes 10 ms), so each `at`, `gpre`, `kind-at` and
`isibs` paid for the whole formula, then walked from the root; `isibs`
computed two ground prefixes from the root for each path literal at each
β node; the lemmas were certificates in the context (copied at each use);
several outputs held whole subproofs or the whole path and were bound
with the occurs check; the Rocq text was built by nested `^`. Now the
formula is an argument, the walk carries its node (position, polarity,
subformula), `isibs` is one walk from the root to the literal per
connection with, for each path literal, the difference between its
ground prefix and that of the instance, the lemmas are a list argument,
and the text is a list of pieces joined once. Conversion time (ground copy,
`icheck` certificate and its Rocq text, no search), median of 5 runs, same
conditions as above; "before" is fccc19d3, "after" 8e4f6a4f:

#table(
  columns: 4,
  [*problem*], [*Rocq text (bytes)*], [*before*], [*after*],
  [SYJ104+1], [608], [0.001], [0.001],
  [SYJ107+1.002], [1735], [0.006], [0.005],
  [SYJ107+1.003], [2195], [0.011], [0.008],
  [SYJ202+1.002], [2641], [0.010], [0.010],
  [SYJ202+1.004], [180763], [1.272], [0.749],
  [SYJ202+1.005], [1944822], [17.436], [8.636],
  [SYJ203+1.002], [1328], [0.004], [0.003],
  [SYJ204+1.006], [29348], [0.115], [0.107],
  [SYJ204+1.007], [62871], [0.256], [0.231],
  [SYJ204+1.011], [1293033], [6.528], [5.222],
  [SYJ204+1.012], [2732832], [13.765], [11.429],
  [SYJ205+1.002], [2878], [0.012], [0.008],
  [SYJ205+1.012], [22473], [0.097], [0.069],
  [SYJ205+1.013], [26012], [0.271], [0.202],
  [SYJ205+1.014], [29910], [0.309], [0.239],
  [SYJ205+1.020], [61845], [0.707], [0.487],
  [SYJ206+1.001], [584], [0.003], [0.003],
  [SYJ206+1.002], [1935], [0.013], [0.014],
  [SYJ206+1.003], [5497], [0.050], [0.036],
  [SYN045+1], [1517], [0.012], [0.010],
  [SYN390+1], [584], [0.001], [0.001],
)

The gain is 1.1 to 2.0 times on the problems above 0.05 s. The time now
grows about as the Rocq text: on SYJ204+1.006, .007, .011 and .012 (128
to 8192 connections, 29 KB to 2.7 MB of text) it takes 3.6, 3.7, 4.0 and
4.2 µs per byte (before: 3.9, 4.1, 5.0 and 5.0); on SYJ205+1.013, .014
and .020, 7.8, 8.0 and 7.9 µs per byte (before: 10.4, 10.3 and 11.4).

*The path, indexed.* `isibs` looked at every literal of the path at each
node on the way to the connected literal $y$, and a reduction searched
the path: per connection, steps in the length of the path times the
depth of $y$. The path is now two string maps, filled when a literal is
put on it (one walk from the root to it): the literals by atom, polarity
and ground prefix (a reduction is one lookup), and the children of β
nodes that a path literal covers, with their ground prefix (`isibs` is
one walk to $y$ with one lookup per β node, whatever the length of the
path). Same Rocq files on the 46 tests, the 18 `icheck` tests and the 21
sample proofs. The paths are short on these problems (at most 13
literals on SYJ204+1.012 and SYJ202+1.005, measured), so the gain is
small. Conversion time, median of 5 interleaved runs on one E-core,
before (8e4f6a4f) / after (ae453bdc), in s: SYJ204+1.006 0.113 / 0.125,
.007 0.244 / 0.250, .011 5.08 / 4.87, .012 11.34 / 11.12; SYJ202+1.004
0.766 / 0.668, .005 9.51 / 6.88. The keys hold the ground prefix as a
string, so a step still costs the length of that prefix.

`icheck` (MesonIConn.v) did the same scan: at each β node on the way to
$y$, every literal of the path, with two ground prefixes recomputed from
the root (`has cov path` in `isibs`), so per connection about
$m d^2$ steps for a path of $m$ literals and $y$ at depth $d$ (each
step also costs the length of a ground prefix). Since 24 December the
path is a trie of keys (the position of a node and its ground prefix in
the instance of the literal below it, as `option bool` strings): putting
a literal at depth $d$ on the path inserts $d$ keys, and `isibs` makes
one step per node on the way to $y$, growing the ground prefix by one
segment and looking the node up in the trie (the length of the key), so
about $d^2$ per connection whatever $m$ (`isibs_on` is the same lemma
about the trie). Rocq check of the 21 sample proofs and of the 18 tests,
median of 5 interleaved runs on one E-core, before (checker and Rocq
files of ae453bdc) / after (18696604; same certificates on these six),
in s: SYJ202+1.004 6.53 / 5.73, .005 73.9 / 53.7; SYJ204+1.006 1.92 /
1.88, .007 2.84 / 2.64, .011 45.5 / 37.2, .012 97.9 / 77.7; the 15 other
sample proofs (0.8 to 2.6 s) and the 18 tests (1.31 / 1.31) within
0.1 s. Conversion to `icheck` (toicheck), median of 5 interleaved runs on
one E-core, before (ae453bdc) /
after (d8631240): SYJ202+1.004 0.653 / 0.679, .005 6.53 / 6.74;
SYJ204+1.006 0.115 / 0.115, .007 0.241 / 0.248, .011 4.94 / 5.12, .012
10.95 / 10.74 (18696604, which ranked the nodes of every extension
clause, was 5 to 19 % slower on the five first).

*Building the database* (`with-index`) took time quadratic in the size of
the problem until 23 December: `std.findall (leaf-of Cs _ _)` returns
copies of its goal, so each of the literals came with a copy of the whole
matrix `Cs`. On ALG200+1 (1428 literals, each copy 1.6 million characters
printed) it took 24 s of the 26 s nanoi needed at stage 1, where nanoCoP-i
proves the problem in 0.42 s (7 extension candidates); the stages of the
10 s schedule (2 s, then 1 s) never got to the search. The goal is now
`leaf-in P E`, a clause given with `==>` that reads `Cs` from its context:
0.15 s for the same database in the same order (same certificates on the
46 tests of `testi.sh`). `index-test.elpi` checks it on a table of 1374
literals.

= What is left

- Speed: on the 22 ILTP problems of *Speed*, nanoi takes from 0.7 to 3.3
  times the CPU time of nanoCoP-i for the same steps (per-problem table
  there); the largest ratio is SYJ203+1.003 (27.9 s against 8.5 s), where
  the final unifications dominate. The traps found are fixed; what is
  measured beyond them is the interpreter (the same prefix check is 3.3
  times slower on Elpi than on SWI-Prolog). Other problems were not
  measured.
- First-order certificates have no checker (`icheck` is propositional);
  design in `FO-CHECK.md` (branch meson-sound), not implemented.
- The earlier full ILTP runs (first version of nanoi) were not redone.
