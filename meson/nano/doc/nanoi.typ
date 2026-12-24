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
steps of both provers are counted, and on 22 problems the full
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

== The extension clause

`e-clause` follows `prove_ec` (l. 85-98) case by case, walking the way of
the database copy from the top clause down:

- *Go down* (l. 87-92). The way enters a nested matrix $J$ of the clause,
  and $J$ was entered in the latest copy of the clause on the path
  (`member(J^K1,PI)`): that copy is reused (`V=V1`) and the walk goes on
  in $J$.
- *New copy* (l. 94-95), unless the latest copy is on the path and has
  the same variables (`\+member(I^K1,PI) ; V\==V1`). The variables of the
  database copy are fresh, but the unification of the two connected
  literals may already have bound them to those of the latest copy: a
  Skolem term holds the variables in scope. Until 24 December nanoi
  tested only whether the clause had variables, and so made, on
  first-order problems, copies that nanoCoP-i refuses (NLP079+1 and
  SET148+4 below).
- *A matrix taken for the way.* Otten's test of the first case,
  `ClaB=[J^K:[ClaB2]|_]`, also holds where the way ends, when the first of
  the other elements of the literal's clause is a nested matrix $J$ with
  one clause. If $J$ was entered in the latest copy, nanoCoP-i reuses the
  copy and goes on with the clause of $J$ taken whole: the extension
  clause is a new copy of that clause in the reused copy (or, by the same
  test, a clause further down). nanoi does the same (`e-clause-all`).
  `Cla=[_:[Cla2|_]|_]` then reads the first element of the literal's
  clause, and the head of `prove_ec`, `IV:Cla`, must match `Cla2`. When
  that element is the connected literal itself, `Cla2` is the first
  character of its prefix: a prefix constant does not match (the case
  fails), a prefix variable, unbound during the search, is bound to a term
  `_:_`, which then acts as a constant in the prefixes of that copy until
  backtracking undoes it. nanoi binds it to the constant `jk`. Measured:
  GEJ010+1, stage 5 (`reo(20), conj, cut`), 4 times.

Not modelled: in that last case nanoCoP-i also writes the term `_:_` in
`MI` in place of the clause of $J$; a later extension into that clause of
the same copy reads it as a clause whose number, copy and variables are
unbound (they then get bound), and two `_:_` terms in prefixes may
unify and bind their parts, which `jk` has no room for. Measured, not
proved, to change nothing: on 8 random propositional problems
(`nanobench/trace-tests`, from `genp.pl`), 7 settings each (stages 1, 2,
3, 5, 6, 7 and `[conj]`, budgets $max(1000, "share" dot 13513 / 111)$),
nanoCoP-i reads such an entry in 27 of the 56 runs (2,063 reads; 0 in the
runs of stages 1-3), and the traces of nanoi and nanoCoP-i are identical
in 55 runs; in the last (JNKS1751+1, stage 3, no read) neither reaches
its budget within 120 s and nanoi's trace is a prefix of nanoCoP-i's
(`nanobench/tracei-tests.sh`).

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
  the 18 tests and the 21 sample proofs), and each lemma use becomes
  `ILem`, or, when no fact closes it, the reused certificate converted
  again at the current place (one case: SYJ107+1.003). A reduction to a
  literal proved off the path is an `ILem` too.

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

*Same steps as nanoCoP-i, first order* (24 December). The step-budget
pilot of branch nano-bench-protocol (20 ILTP first-order problems, the
12 stages with budgets of $max(1000, "share" dot 150000 / 111)$ extension
candidates) found three problems where nanoi and nanoCoP-i took
different steps: SET148+4 (stage 4: 1443 against 1367), GEJ010+1 (stage
5: 9758 against 9782) and NLP079+1 (nanoCoP-i proves it at stage 1 with
751, nanoi at stage 12). Both provers were traced (`nanobench/tracei.sh`,
with `tracei.elpi` and `results/nanocopi-trace.diff`: each literal tried
with its polarity, predicate and remaining path length, each extension
candidate with the remaining path length, each start) and the traces
compared line by line. Causes, both in the extension clause (above):
NLP079+1 and SET148+4, a new copy that nanoCoP-i refuses because the
connection had bound the copy to the latest one (`V\==V1`); GEJ010+1, the
matrix taken for the way (4 times at stage 5). Neither is in the
instrumented copy of nanoCoP-i (its diff adds only the counter and the
budget) nor in the translation. After the two fixes the traces are
identical at every stage run on the 20 problems (38 stages; on a stage
stopped by its budget, up to the budget): the three now give 1367 (stage
4), 9782 (stage 5) and 751 (stage 1). The 46 tests give the same
verdicts and the 28 proved ones the same certificates, and the 21 sample
proofs below the same `steps` counts and the same Rocq files.

The random problems of `nanobench/trace-tests` (above, The extension
clause) found a third difference: nanoCoP-i marks a literal's database
entry as ground only if its clause, as a Prolog term, is ground
(`ground(C)`, l. 123), and a clause holding a nested matrix never is (the
copy number $K$ of $J^K$ is unbound in the database); at the path limit
such a literal is refused. nanoi looked only for variables (the same
slip was fixed in nano earlier). On JNKS1487+1 nanoi took 1,211 steps
where nanoCoP-i took 1,217 (stages 2, 5, 6, 7) and 1,823 against 1,826
(stage 1). With the fix the 38 pilot stages, the 46 tests, their 28
certificates and the 21 sample proofs (steps and Rocq files) are
unchanged. The 21 Rocq files of these code changes all compile
(`rocq compile`, `icheck` by `vm_compute`, 21 of 21).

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

- SYJ203+1.003: the same steps, but nanoi is slower. Setting 1 alone:
  nanoCoP-i takes 9.8 s CPU, 6.1 s of it in the 23920 final unifications;
  nanoi reaches the same 23920 final unifications in about 60 s, 37 s of
  it in `solve`: about 6 times slower in both parts.
- SYJ205+1.020: nanoCoP-i finds the proof with the same 1165 extensions
  but spends 15 s CPU; most of it is printing the proof (more than 64 MB
  of output with the leanTPTP proof format of the run script).

On SYJ204+1.012 (8295 extensions, same steps) nanoi needs 1.75 s CPU, close
to the 2.35 s of stage 1: in an earlier run under load 15 it missed stage 1
and was proved at stage 12.

*Rocq.* `nanobench/rocqi.sh` on the 21 proofs of the sample (23 December, after
the two fixes below; 4 GB per run, 1 job, load about 8): all 21
certificates are accepted by Rocq (`nanobench/results/nanoi-rocq-sample21.txt`).
Rerun after the cleaning pass (same day, load 8 to 10): again 21/21, with
the same Rocq files and times within 10 %.
18 convert in at most 1.3 s and 82 MB and are checked in at most 4.6 s;
the three largest: SYJ204+1.011 conversion 7.4 s / 412 MB, Rocq 38 s /
1.2 GB; SYJ202+1.005 15 s / 787 MB, Rocq 59 s / 1.6 GB (3122
connections, 120 `ILem`); SYJ204+1.012 15 s / 923 MB, Rocq 87 s / 2.2 GB.
Before, 19 were accepted and 2 not produced: SYJ202+1.005 (120 lemma
uses, expanded since `icheck` had no lemma rule: out of 8 GB in 6
minutes) and SYJ205+1.020. What `icheck` proves: the formula is forced
in every finite Kripke model (`icheck_sound`), not yet a Rocq proof of
the Prop goal (that needs phase B2 of SOUNDNESS-PLAN.md). The conversion
is not linear: on SYJ205+1.012 to .020 the time grows about as the
square of the certificate (`gpre` walks from the root at each use).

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

*Speed.* Measured on these problems nanoi is about 6 times slower than
nanoCoP-i on SWI-Prolog for the same steps. Removing arithmetic from the
loop (unary limit), indexing the database and keeping the lemma facts
small were needed to get there.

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

- Speed (about 6 times slower than nanoCoP-i for the same steps).
- The entry `_:_` that nanoCoP-i writes in `MI` when it takes a matrix for
  the way is not modelled (see The extension clause): no difference in
  steps measured where it is read (27 runs), not proved.
- nanoCoP 2.0 (classical) has the same `prove_ec`; nano and nanoCoP
  have identical traces on 164 stages of 19 of the 20 FOF pilot problems
  (branch nano-faithful); nano does not load the 20th in 4 GB.
- First-order certificates have no checker (`icheck` is propositional);
  design in `FO-CHECK.md` (branch meson-sound), not implemented.
- A lemma that no fact closes (its reused literal comes after it in
  `icheck`'s order) is still expanded: once on the 18 tests and the 21
  sample proofs (SYJ107+1.003).
- The conversion is not linear: `at`, `gpre` and `isibs` walk from the
  root at each use. Making it linear means carrying the current node and
  its ground prefix through the whole walk (`down`, `node`, `cert`), not a
  small change. A local try, `isibs` keeping the path literals that still
  cover the current node, was slower (SYJ204+1.012: 18.7 s against 13.2 s,
  one run each, load 8) and was dropped.
- The earlier full ILTP runs (first version of nanoi) were not redone.
