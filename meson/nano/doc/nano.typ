#set document(title: "nano: nanoCoP 2.0 in λProlog")
#set page(paper: "a4", margin: 2.2cm, numbering: "1")
#set text(size: 10.5pt, lang: "en", region: "gb")
#set heading(numbering: "1.1")
#show raw.where(block: true): block.with(fill: luma(245), inset: 6pt, radius: 3pt, width: 100%)

#align(center)[
  #text(size: 16pt, weight: "bold")[nano: nanoCoP 2.0 in λProlog]
  #v(2pt)
  `meson/nano`
]

This document describes `nano.elpi`, a classical first-order prover
written in λProlog and run with the standalone Elpi interpreter (Elpi
4.1.1; Elpi 4 syntax, `data` and `symb` declarations). Its search is the one of Otten's nanoCoP 2.0 (file
`nanocop20_swi.pl`, cited by line below): same matrix, same rules, same
order of the alternatives, same settings and strategy schedule. It
explains how each Prolog device of nanoCoP is expressed in λProlog, how
the port was checked, the certificate format, and the results.

= The calculus

nanoCoP implements Otten's non-clausal connection calculus (J. Otten,
"A Non-clausal Connection Calculus", TABLEAUX 2011; "nanoCoP: A
Non-clausal Connection Prover", IJCAR 2016; "The nanoCoP 2.0 Connection
Provers for Classical, Intuitionistic and Modal Logics", TABLEAUX 2021).

A formula is valid when every path through its matrix contains a
connection: two literals with the same atom (after unification) and
opposite polarities. The matrix of the signed formula $F^0$ is a set of
clauses; a clause is a set of elements, literals and matrices:

- an *α formula* ($A or B$ at polarity 0, $A and B$ at 1, $A -> B$ at 0)
  gives a matrix (the clauses of both sides): a path goes through every
  clause of a matrix;
- a *β formula* ($A and B$ at 0, $A or B$ at 1, $A -> B$ at 1) gives a
  clause (the elements of both sides): a path goes through one element;
- a *γ formula* ($forall$ at 1, $exists$ at 0) gives a variable, bound by
  each clause below it; a clause may be copied, with new variables;
  a *δ formula* ($forall$ at 0, $exists$ at 1) is Skolemized.

The rules act on a clause to prove under an *active path*: *start* (a
clause of the matrix, with the empty path); *decomposition* (a matrix
element is proved by one of its clauses); *reduction* (a literal is
closed by a complementary literal of the path); *extension* (a literal
$x$ is connected to a complementary literal $y$ of a copy of a clause,
and the *extension clause* of $y$, what is left of that clause, is
proved with $x$ added to the path). nanoCoP adds regularity (no literal
twice on the path), lemmata (a literal proved earlier in the clause or
above is closed), iterative deepening on the path length and, in its
settings, restricted backtracking.

= nanoCoP's search and its λProlog form

== The matrix

nanoCoP's `bmatrix` (l. 102-153) builds an indexed matrix: every
clause is `(I^K)^V:C`, with its index $I$, copy number $K$ and variables
$V$ (the universal variables met since the clause above; a clause copies
them with `copy_term`); every matrix is `J^K:M`. It orders the two
sides of an α or β formula by their number of paths, fewer first, and
flattens nested α and β formulas. The λProlog matrix has the same shape
and the same indices; a clause binds its variables:

```
symb lit : pol -> form -> elem.        % a literal
symb mat : int -> list clause -> elem. % the matrix J: its clauses
symb cl : int -> abs (list elem) -> clause.      % the clause I
symb ab : (ind -> abs A) -> abs A.     % a variable of the clause
```

The translation goes under a γ formula with `pi`, and a higher-order
pattern then binds the variable in each clause of the matrix below,
which is nanoCoP's copy of the pending variables at each clause:

```
bm-shape (s-gamma P B) Xs I I1 J Cs N :-
  pi x\ bm P (B x) [x|Xs] I I1 J (Cx x) N, bind Cx Cs.
bind (x\ [cl I (B x) | Cs x]) [cl I (ab B) | Bs] :- bind Cs Bs.
```

A Skolem term is nanoCoP's `I^FreeV`: `sk I Xs`, the δ formula's index
applied to the variables above it. The setting `conj` builds the
conjecture and the axioms apart, conjecture first (l. 104-110); `reo(N)`
permutes the clauses of every matrix by nanoCoP's pseudo-random rounds
(`reorderC`, l. 179-194), with the same numbers. Path numbers are floats
(Prolog has big integers; two numbers above $2^53$ may compare
differently).

== The search

#table(
  columns: 3,
  [*nanoCoP (Prolog)*], [*nano (λProlog)*], [*why*],
  [`lit/4` facts asserted for each literal, with its β-clause (`assert_matrix`, l. 161-174); first-argument indexing; each retrieval copies the fact],
  [one hypothetical clause `pi x1 .. xn\ literal P A G Route` per literal, added once with `==>`; `:index(1 1)` on polarity and predicate symbol],
  [the `pi` of the clause renames its variables at each use: the copy is λProlog's, no `copy_term`],
  [path: a list argument, `member` + `unify_with_occurs_check` (reduction)],
  [`path P A` facts added with `==>`, newest first as the list],
  [scoped to the subproof, undone on backtracking; Elpi's unification has the occurs check],
  [lemmata: a list `Lem`, extended for the rest of the clause],
  [`lemma P A ==> prove D Es Cs`],
  [same scope by construction],
  [`PI` (indices on the path) and `MI` (matrix with the current copies), lists threaded through `prove` and `prove_ec` (l. 77-87)],
  [`entered J K`, `in-clause I K Vs`, `copied I K` facts added with `==>`],
  [the current copy of a clause is the newest `copied` fact (or its enclosing clause's copy)],
  [copy number $K$ = length of `PI`],
  [$K$ = path length + 1],
  [both grow along a branch; then the clause proved at path length $D$ is of copy $D$],
  [clause copy: the fresh variables of a `lit/4` retrieval],
  [application of the clause binder (`inst`), or the variables of the route],
  [HOAS],
  [`pathlim` flag: `assert` when the bound refuses an extension, `retract` before the next bound (l. 41-45, 68-69)],
  [a safe (`new_safe`, `stash_in_safe`, `open_safe`), new for each bound],
  [the only side effect that must survive backtracking; a safe is Elpi's store for it],
  [settings list, `member(cut,Set)`],
  [one clause `setting O :- std.mem! Set O` for the search],
  [looked up where used, as `member`],
  [`(member(cut,Set) -> ! ; true)` after closing a literal (l. 73)],
  [`restricted G :- setting cut, !, G, !.`],
  [restricted backtracking *is* a cut: kept],
  [`\+`, `==` for regularity and lemmata],
  [`not`, `==`],
  [identity, not unification: kept],
)

The rules, as in `prove/8` (l. 47-74):

```
prove D [mat J Cls | Es] [c-dec I Vs C | Cs] :-   % decomposition
  std.mem Cls Cl, open-clause Cl I Vs Fs,
  (entered J D ==> in-clause I D Vs ==> prove D Fs C),
  prove D Es Cs.
prove D [lit P A | Es] [C | Cs] :-                % lemma, reduction, extension
  not (irregular [lit P A | Es]),
  restricted (close D P A C),
  (lemma P A ==> prove D Es Cs).

close _ P A (c-lem P A) :- lemma P B, A == B.
close _ P A (c-red Q A) :- flip P Q, path Q A.
close D P A (c-ext Q A I K Vs Cs) :-
  flip P Q, connect D Q A R, ext R 0 I Vs Es, extended, K is D + 1,
  (path P A ==> copied I K ==> in-clause I K Vs ==> prove K Es Cs).
```

*The extension clause* (`prove_ec`, l. 77-87). The route of a literal
lists, from the top-level clause down, each clause on the way (index,
variables, other elements) and the matrix taken. At each clause, the
copy of `MI` is kept if the path went into the matrix taken (its
variables are unified with that copy's); otherwise a new copy is made,
unless the clause is on the path with the same variables, and the
extension clause is what is left of the route from there:

```
ext (step I Vs _ J R) Kp I' Vs' Es :-
  current I Kp Kc, entered J Kc, in-clause I Kc Vs, ext R Kc I' Vs' Es.
ext (last later I Vs [mat J [cl I2 A] | _]) Kp I' Vs' Es :- % see below
  current I Kp Kc, entered J Kc, in-clause I Kc Vs,
  inst A Ws Fs, ext (last later I2 Ws Fs) Kc I' Vs' Es.
ext R Kp I Vs Es :-
  head R I Vs, current I Kp Kc, not (in-clause I Kc Ws, Vs == Ws),
  beta R Es.
```

The second rule copies a detail of nanoCoP. Its β-clause has no mark
for a step of the route: `prove_ec` (l. 79) takes a first element that
is a matrix of one clause, `[J^K:[ClaB2]|_]`, for a step. The β-clause
of a literal of the clause itself (route `last`) has that shape when the
first element of the clause is a matrix of one clause (a clause with
variables under a β node, as $forall y. (q(y) and s)$ before the
literal); nanoCoP also checks that the clause starts with a matrix
(`Cla=[_:[Cla2|_]|_]`, l. 80), so a literal first in its clause is
excluded: the route records which case it is (`first`, `later`).
nanoCoP then takes it for a step: if the path went into that
matrix of the copy in `MI`, the extension clause is that inner clause
alone (a new copy, unless it is on the path with the same variables),
tried before the usual one, the whole clause. The connected literal is
not in it; the other elements of the clause are those of the copy in
`MI`, proved elsewhere in the proof. nano does the same, so that its
traces stay nanoCoP's (found on GRP644+1, below). The Rocq checker
`fcheck` (`../MesonFCheck.v`) accepts such steps: by the stop rule of its
`isibs` when the matrix is a whole child of the β node above it, by its
rule `FBetaOne` otherwise. Both are tested on certificates found by hand
(`../nanocheck/gaps.elpi`: `g6`, `g7`); none of nano's 140 TPTP
certificates of the FOF sample uses the step (`../FO-CHECK.md`, section 9).

*The bound* (l. 68-69): an extension into a clause without variables and
without matrix (nanoCoP's `ground/1` on the clause: a matrix carries the
unbound copy number) is never bounded; otherwise the path length must be
below the bound, and when it is not, the flag is set. The literals are
tried in nanoCoP's order; at the bound the route of a literal (its `_`
argument is not bound) is fetched again, by its key `pr I N` (clause,
position), only when the literal is allowed:

```
connect D Q A R :- limit L, D < L, !, literal Q A _ _ R.
connect _ Q A R :- literal Q A G Id _, allowed G Q A Id R.

allowed ground Q A Id R :- literal Q A ground Id R, !.
allowed nonground _ _ _ _ :- flag S, set-flag S, fail.
```

The reason is Elpi's cost of binding: binding a variable of the goal
to a term of a clause copies the term, and the route holds the other
elements of each clause on the way (nested matrices included). At the
bound most matching literals are refused (79 % of 175,908 matches on
GEO222+1, 93 % of 141,366 on NUM468+2). Fetching the route only for the
allowed ones lowers the CPU time by 4 to 22 % (medians of 6 interleaved
runs: GEO222+1 2.25 → 2.16 s, GEO189+3 0.72 → 0.66 s, NUM468+2 1.21 →
0.94 s), with the same extension counts. Another change of the same kind (the
decomposition rule passing the clause as input instead of binding it)
gave nothing measurable and was dropped.

*Start and deepening* (l. 34-45). The start clause is a clause of the
conjecture (setting `conj`) or a positive clause (`positiveC`, l. 92-99);
with `scut` only the first one. The bound starts at 1 and grows only if
the flag was set; `comp(N)` restarts at 1 without settings (complete
search) when the bound reaches $N$, or when the incomplete search ended
without setting the flag.

*Prolog devices kept.* Cuts: the restricted backtracking above, the
single start clause of `scut`, and in deterministic helpers (`elems`,
`mreord`, `shape`); `not` and `==` (regularity, lemmata, the new-copy
test); the safe. Constraints are not used: no check of the search waits
on a variable.

*Elpi signatures.* The deterministic predicates (matrix, reordering,
index, routes) are declared `func`, so Elpi checks that they leave no
choice point; the search predicates are `pred` with modes. The
predicates that only build data (`fewer-first`, `elems`, `reorder-mat`,
`mreord`, `positive`, `beta`, ...) are declared `:nooc`: their outputs
are fresh and bound to input data, so the occurs check cannot fire and
is skipped. The search predicates keep it: it makes their unification
sound, as nanoCoP's `unify_with_occurs_check`.

== How the port was checked

A copy of nanoCoP 2.0 and a copy of nano (both outside the repository,
for the check only) print each extension (path length, clause index of
the extension clause) and the bound at each iteration. On Pelletier 38
(as a TPTP file), GEO180+1, GEO222+1, COM007+1 and AGT014+2, with the
settings `[cut,comp(7)]`, `[reo(22),conj,cut]`, `[scut]`,
`[noeq,scut]`, `[reo(30),conj,scut,cut]` and `[]`, the two traces are
identical up to where the slower prover was stopped (up to 37,252
extensions). The checks found four differences, all fixed: a disjunction
in the new-copy test that gave two solutions, the new-copy test itself
(nanoCoP compares the variables after unification, `V\==V1`), the
groundness of a clause holding a matrix, and `std.mem!` (input mode in
Elpi 3: it does not bind `reo N`, so `reo` and one case of `comp` were
ignored). A fifth was found later by the step counts on the TPTP sample
(`../nanobench/README.md`): on GRP644+1 (`[cut,comp(7)]`) nanoCoP made
1,776 extensions and nano 1,772. The traces part at nanoCoP's extension 1,036:
at path length 2 nanoCoP extends the literal $not v_3(X)$ into clause
524, then extends inside it once more, fails and goes on with clause
512, where nano went to 512 at once (twice in the run: 4 steps). The
literal $v_3(X)$ is in clause 512, next to a matrix whose only clause
is 524, and the path was inside that matrix: the step shape above.
With the rule for it the two traces are identical (1,776).

*Elpi cost note.* Elpi's unification has the occurs check: binding a
variable to a long list built before costs the length of the list. The
first `mreord` built its lists tail first and took 4.4 s on AGT014+2
(0.6 s after building them head first).

= The problem: nanoCoP's formula

The TPTP loader (`../nanobench/tptp.ml`) builds the formula nanoCoP
proves (`nanocop_tptp2.pl`, `nanocop_main.pl`): premises in file order,
an included file as one premise, & and | nested to the right (Prolog's
`xfy`), premises $=>$ the first conjecture, or $not$ premises without
one; when $=$ occurs, `leancop_equal`'s axioms (reflexivity, symmetry,
transitivity, then the substitution axioms of the predicates and of the
functions, in the order of its `collect_predfunc`) are added as
`(axioms, premises) => conjecture`. `$true` and `$false` are nanoCoP's
`(true___ => true___)` and `(false___ , ~ false___)`; nano reads its `top`
and `bot` the same way.

= Strategy schedule

nanoCoP 2.0 (`nanocop.sh`) runs 20 settings one after the other, each in
a new Prolog process for a share of the time limit $T$
(`share * T / 111 + 1` CPU seconds): `[cut,comp(7)]` 15 %,
`[reo(22),conj,cut]` 20 %, `[scut]` 10 %, ..., `[]` 99 % (the list is in
`../nanobench/run.sh`). A proof ends the run; so does a failure of a
complete setting (`[cut,comp(7)]`, `[]`). `noeq` means no equality
axioms. `../nanobench/run.sh` does the same with one `nanorun` process
per setting (`nanorun -set "reo 22, conj, cut"`, `-noeq`), CPU limit by
`ulimit -t`, the whole run cut at $T + 15$ s as by our runner of
nanoCoP. In Elpi, `nano-set Set F C` searches with one setting, and
`nano F C` is nanoCoP's `prove/2`: `[cut, comp 7]`.

= Certificates

nanoCoP returns a compact proof (nested lists of clause indices,
TABLEAUX 2021, §3.6) that no tool checks. nano returns a derivation with
the clauses used and their variables, instantiated by the search:

```
symb c-start : int -> list ind -> list cert -> cert. % start clause I
symb c-dec : int -> list ind -> list cert -> cert.   % clause I of a matrix
symb c-lem : pol -> form -> cert.       % lemma
symb c-red : pol -> form -> cert.       % reduction with this path literal
symb c-ext : pol -> form -> int -> int -> list ind -> list cert -> cert.
                                      % extension: the literal, the
                                      % extension clause I, its copy K
                                      % and variables, its proofs
```

One certificate per element of a clause, in order. Rocq checks them:
`../nanocheck/tofcheck.elpi` translates a certificate for the checker
`fcheck` (`../MesonFCheck.v`, sound with the axiom `classic`; ground
terms are shared: a table of Skolem and application entries, a term is
an index), and the tactic `nano` (`../MesonNano.v`) does the same on a
Rocq goal, adding equality axioms when `=` occurs and reading goals over
several types (`../FO-CHECK.md`, section 9).

*Step count.* `extended` is called at each extension (the step
nanoCoP counts as `prove_ec` succeeding); it does nothing, and
`nanorun` puts a counting clause in front of it. On GEO180+1
(`[cut,comp(7)]`) and COM003+1 (`[reo(20),conj,cut]`) nano and an
instrumented nanoCoP count the same number of extensions, 6,022 and
2,160; so do all 134 problems of the TPTP sample that both prove, each
with the setting that proved it (`../nanobench/README.md`).

*Cost of the certificate.* Six TPTP problems proved by `[cut, comp 7]` in
0.3 to 2 s (AGT014+2, COM016+4, CSR057+1, GEO189+3, GEO222+1,
NUM468+2), 5 runs each, interleaved, with the certificate and with a
throwaway copy without it (not committed); load 13 on 14 cores. Sum of
the medians: 5.49 s with, 5.06 s without (+8 %); the spread of the runs
of one problem is 30 to 60 %, so the difference is within the noise.

= Tests and results

`problems.elpi` holds Pelletier's problems 1-46 (JAR 1986) and 12
invalid formulas; `test.sh` runs each with `nano` (`[cut, comp 7]`).
All are answered correctly within 60 s except Pelletier 38: nanoCoP 2.0
itself does not prove p38 within 60 s, neither with `[cut,comp(7)]`,
`[]`, `[scut]`, `[cut]` nor with its full schedule, and neither prover
proves it in 600 s CPU with `[cut,comp(7)]` (measured). The other 57 problems take at most 0.1 s of search each
(p34). The invalid formulas end with a failure: the
flag is never set (no connection reaches the bound).

TPTP results are in `../nanobench/README.md`. Rocq accepts the
certificates of the 45 proved Pelletier problems and of the three
problems of `../nanocheck/gaps.elpi` (`../nanocheck/test.sh`: 48 of 48;
`../tests/NanoPelletier.v`) and of the 140 problems nano proves in the
600-problem FOF sample (`../nanocheck/tptp-check.txt`).

= What is left

- Speed: on the 20 sample problems with the most steps, same search,
  nano takes 0.74 times nanoCoP's CPU time under SWI-Prolog (median of
  the ratios; `../nanobench/README.md`), but each entry of the
  schedule loads and translates the problem again, as nanoCoP does.

= Intuitionistic logic (nanoCoP-i) <intuitionistic>

Not part of this file. nanoCoP-i (Otten, ARQNL 2016; TABLEAUX 2021) keeps
the matrix, the rules and the copies, and adds a prefix to every
literal; a connection must also unify the prefixes (`nanoi.elpi`,
described in `nanoi.typ`).
