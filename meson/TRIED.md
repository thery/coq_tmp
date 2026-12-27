# What was tried

A record of the attempts on meson, nano, nanoi, nanoi_kripke and the
preprocessor (prep/): what was tried, what happened, what was kept.
Newest first. Each figure names the set it was measured on.

## The slow Qed of nanoi over several types (branch nanoi-qed)

- **The domain copied at every binder: sort variables** (kept: the
  rebuilt proof generic in the domain, the domain named once). On
  mulmDl of tests/eval (main e58f9f01, CPU 6, user s): tactic 1.0, Qed
  38.5, nanoi_kripke 0.46 + 0.15.  Measured by redefining the Ltac
  nanoi_vm_close with `time abstract` around each piece: the type of
  the rebuilt term H 0.36, the cast of H 0.42, the cast of the
  conclusion of nanois_sound to the goal 38.2 with vm_cast_no_check,
  37.7 with exact, 39.0 after `change` to the cbv normal form (both
  sides computed in 0.01 s); then a trivial `assert True by abstract
  exact I` first: 32.4, and every piece after it cheap.  So the cost is
  in the proof state left by the tactic, not in a conversion: `Show
  Universes` lists 23875 sort variables after nanoi's tactic (about
  2000 after nanoi_kripke's), 13007 of them from `coq.typecheck H`
  (skipped: 36 defined ones left, Qed 31.7).  Counting the global
  references of H: nat 2883, unit 358, Monoid.AddLaw.type 358, sigT
  304: the domain D = {j & Sm j}, whose table of sorts Sm is copied at
  every binder and quantifier of the rebuilt proof (the tables Fw and
  guardP were already named once, nano-share).  Now the rebuilt proof
  takes the domain as an argument and H names D once by a let:
  mulmDl 3805 sort variables, tactic 0.51, Qed 0.90.  Open set (budget
  20000, full check): 31 proved as before, user time of these 31 85 s
  (940 s on nanoi-gain with the and_ind rule, which main does not have;
  card1 468 -> 18 s, rot_cycle 205 -> 5.9 s; with main's proj1/proj2:
  mulmDl 40.0 -> 2.9 s, rotr_cycle 62.7 -> 3.9 s); dev set 24 proved, all checked by Qed, 167 s in all
  (3884 s on the branch nanoi-gain before the merge).  The 7 ILTP
  problems (one-type route): byte-identical outputs, same times.

## Why nanoi missed lemmas that nano proves (branch nanoi-gain)

- **The facts were curried premises: the prefix unification blew up**
  (kept). On the open set (tests/eval, budget 20000, one process per
  lemma, CPU 6), nano proved 8 lemmas of div.v that nanoi did not
  (divnAC, modnDr, modnMr, modnDmr, eqn_modDr, modnMmr, gcdnDr, gcdnMr).
  The formula of modnMr given to nanoi (printed from the tactic, first
  slice of the preprocessor), run in plain Elpi with nanoi.elpi
  (~/claudeExp/nanoi-gain/elpi): nanoi finds the connections in 94 calls
  of close, then the final prefix unification takes 253710 calls of
  tunify (one final unify-all of 6 equations, 16057 calls of unify-all with
  its backtracking); the
  step budget counts both (rb-search), hence "no proof found".  The
  goal was `H1 -> .. -> Hn -> G` (the facts, the equality axioms of
  types.elpi, the typing axioms): each premise sits under the
  implications before it, each a prefix constant of nanoi, and the T-string
  unification spreads these constants over the prefix variables of the
  facts in many ways.  nanoCoP-i is given TPTP problems as
  `(A1 & .. & An) => C`.  The same formula with the premises joined: 160
  calls in all (left-nested &) or 966 (right-nested &, as kept).
  Ruled out on this formula: comp 7 instead of comp 6 (108 calls of
  close instead of 94, the same tunify cost; in the tactic still no proof
  within 20000); the path limit 12 (the proof is at depth 3).
  The fix: rb-premises (nanoi-reify.elpi) joins the facts into one
  premise `A1 /\ .. /\ An -> G`, proved by `conj H1 (.. Hn)`; over
  several types (nanoi-sorts.elpi, ts-reify) the equality axioms and the
  facts are joined, then the typing axioms (ts-join).  Both nanoi and
  nanoi_kripke.  Results on f00e822d (all checked by Qed): open set 14 ->
  21 with both tactics (7 of the 8 gained: eqn_modDr still not), none
  lost, the steps of every lemma proved before lower (gcdn_modl 18734 ->
  2080, modnDm 18625 -> 2147); dev set (tests/dev) 7 -> 24 with both,
  none lost.  Facts only (first step, nat goals of div.v): 4 of the 8.
  The 7 ILTP problems (no facts): byte-identical outputs.
- **The and-left rule of the nanoi rebuild** (tried and_ind, then lets;
  kept proj1/proj2 as on main). With the premise joined, the rebuild
  splits it with proj1/proj2, each use of a part copying the projections
  and the statements of the conjunction: count_nseq (dev, before the
  merge of main) 140379 nodes, 745 s; with and_ind 44310 nodes, 359 s.
  But after the merge of main 0605ebc3 (CPU 6, nanoi, user s), and_ind
  / proj1-proj2: AGT002+2 30.7 / 22.1, has_predT 73.4 / 63.6, mem_seq1
  58.0 / 52.2, rotr_cycle 72.6 / 62.7, mulmDl 48.8 / 40.0, dvdn_gcdl
  12.1 / 14.8, leq_add2r 14.4 / 24.6; lets for the two parts (named
  once): AGT002+2 39.4, has_predT 75.8, mulmDl 54.1.  The number of
  nodes does not predict the time (leq_add2r: 30300 nodes, 24.6 s;
  has_predT: 16027 nodes, 63.6 s).  Where the time goes (mulmDl, `Time`
  on the tactic and on Qed): tactic 1.1 s, Qed 38.3 s, i.e. the
  kernel's check of the rebuilt term and of its conversions
  (vm_cast_no_check of nanoi_vm_close); stop mode (search and rebuild)
  2.4 s on has_predT; nanoi_kripke does the whole lemma in 2.4 s.
- **After the merge of main 0605ebc3 (prep step match)** (same runner,
  budget 20000, CPU 6; main's figures: tests/eval/baseline/match/ma3.*):
  open set 23 -> 31 with nanoi and with nanoi_kripke (card1, divnAC,
  gcdnDr, gcdnMr, modnDmr, modnDr, modnMmr, modnMr gained, none lost);
  dev set 9 -> 24 with nanoi_kripke (checked by Qed) and with nanoi in
  stop mode (search and rebuild; Rocq's check of the 24 terms done on the
  branch before the merge, with proj1/proj2).  Times: nanoi_kripke
  lower or equal on every lemma proved by both (modnDm 2.43 -> 1.99 s);
  nanoi higher on most (addmC 7.5 -> 9.3 s, mulmDl 38.0 -> 49.5 s,
  rot_cycle 178.9 -> 204.9 s), and card1, new, takes 468 s with nanoi
  (7.6 s with nanoi_kripke): Rocq's check of the rebuilt term.  These
  nanoi times were measured with and_ind; with proj1/proj2 (kept):
  mulmDl 40.0 s, rotr_cycle 62.7 s (main: 38.0, 62.0).

## Cleaning of the nanoi rebuild (branch nanoi-rebuild-clean)

- **Readability pass on nanoi-rebuild.elpi and nanoi-sorts-rebuild.elpi**
  (kept). The terms of the certificate (grounding, hash-consed table) in
  their own section; one `has-atom` for the three atom lookups (search,
  left-imp, ready); the body of `rt-fun` reused instead of a second `rt`
  walk; the candidates put in the context once in `rebuild` instead of
  at each deepening step (`rb-cands` dropped); `if` instead of cut
  disjunctions; the `D = D` leftover out; stale comment of `instances`
  (eigenvariables) fixed; one comment per predicate. Checks against
  origin/main 863dda1a (CPU 2): the 7 rebuilt files of make give the same
  output (up to line numbers of warnings in the generated Elpi file); the
  7 problems AGT002+2, AGT004+2, AGT015+1, AGT017+1, KRS137+1, SYJ018+1,
  SYJ001+1.015 with nanoi and nanoi_kripke give byte-identical outputs
  (printed proof term and Print Assumptions). User time, 3 runs each,
  interleaved: AGT002+2 base 8.25, 7.94, 8.36 s, new 8.22, 8.19, 8.30 s;
  SYJ018+1 base 4.15, 4.61, 4.20 s, new 4.09, 4.24, 4.18 s.

## Speed of the reification (branch nanoi-prof)

- **The proof server keeps an old Elpi file** (rocq-mcp-evolve on
  rocq92-tofix, 26 December): a file accumulated with `Extra Dependency
  "nano_rocq.elpi"` + `Elpi Accumulate File` and opened with `open` is
  read once per server process; after the file is changed on disk (and
  rebuilt by make), a new `open` still sees the old content (a predicate
  added in between is "unknown").  `make` reads the new file; only the
  server is affected.  Work-around: a copy of the bundle under a new
  name (zz_probeN.elpi) for each change, deleted afterwards.  Where the
  cache lives (rocq-elpi's cache of accumulated files, or the server's)
  is not checked.

- **Where the time of nanoi goes on AGT002+2 now** (main 4beffb67 with
  the unary numbers below, CPU 6, means of 3 runs, wall-clock timers in
  the tactic): user time 10.6 s = loading the files 0.6 s + the tactic
  9.2 s + Qed 0.44 s. In the tactic: the preprocessor 0.54 s, the
  reification rq-rf 2.24 s, nanoi's search 3.11 s, the rebuild of the
  proof 0.52 s (candidates 0.25 s, of which kinds 0.01 s; sfr 0.10 s;
  deepen 0.17 s), refine (Rocq's type check of the rebuilt term) 1.80 s;
  not measured: 0.55 s in ni-solve outside rb-prove and refine (finding
  the domain, the test for several types) and 0.37 s outside solve
  (reading the goal into Elpi). In rq-rf (probes with the server, one
  run each, noisy): reading the symbols of atoms and terms (`rq-sym-of`)
  about 0.8 s, the symbol tables about 0.4 s.
- **The unary numbers of the symbols built eight successors per call**
  (nanoi-reify.elpi `unary`, kept). nanoi's terms carry the number of
  their symbol in unary (`fn (fsuc .. fz)`, walked by nanoi's `addco`,
  so the encoding stays); AGT002+2 has about 140 function symbols and
  the reification builds the number at each of its ~3900 term nodes.
  With the term building stubbed out (a probe with the server) rq-rf took
  1.0-1.3 s less; with eight successors per call it took the same as the
  stub, and the formula built is the same (`==`). Pinned (CPU 6, 3 runs
  each, profile): rq-rf 2.84 -> 2.24 s on AGT002+2, 2.82 -> 2.22 s on
  AGT004+2, 2.17 -> 1.88 s on AGT015+1, 2.12 -> 1.89 s on AGT017+1. User
  time (main 4beffb67 then the change, alternated, load 6.6-7.5): AGT002+2
  11.27 11.23 10.94 -> 10.88 10.74 10.85 s, AGT004+2 9.72 9.81 9.48 ->
  9.25 9.20 8.92 s, AGT015+1 7.33 7.29 7.24 -> 6.86 6.83 6.77 s, AGT017+1
  7.21 7.06 7.27 -> 6.80 6.53 6.68 s. The 7 problems below give
  byte-identical outputs with nanoi and nanoi_kripke; the 14 files make
  rebuilds from the Elpi bundles (MesonNano*, 11 test files) give the same
  output. The 153 ILTP first-order problems, 4beffb67 then the change, one
  run each, CPU 6: nanoi 153/153 both, all closed, sum 316.3 -> 314.0 s;
  nanoi_kripke 153/153 both, the same axioms, sum 471.4 -> 469.2 s; no
  problem over 1 s moved by more than 15 %.
- **The rest of prep2's slowdown, in the reification.** Timers in the
  solve of d3647d13 (before prep2) and cbce80a6 (after), same runs: nanoi's
  search unchanged (2.91-3.56 s both), rq-rf +0.24 to +0.41 s (AGT002+2
  3.31 -> 3.58 s, AGT004+2 3.36 -> 3.69 s, AGT015+1 2.81 -> 3.05 s,
  AGT017+1 2.78 -> 3.20 s): the type check `rq-non-dependent` added at
  each argument, replaced below by one type per symbol.

- **Why prep2 made the AGT problems slower: the section variables
  looked up in a list** (prep/ho.elpi, kept). Measured on AGT002+2,
  AGT004+2, AGT015+1, AGT017+1, CPU 6, 3 runs each, wall-clock timers in
  the tactic: before prep2 (d3647d13) the preprocessor took 0.19-0.26 s,
  after it (cbce80a6) 1.06-1.24 s; loading the files is unchanged (0.6 s
  both). The steps of prep-problems on AGT002+2: unfolding the goal
  0.37 s, then `prep-def-eqs`, `prep-helpers`, `prep-def-eqs` 0.20 s each,
  each starting with the walk `ho-nothing-to-add`. Both test at every
  constant of the goal whether it is a section variable with `std.mem!`
  on the list of the section variables: a TPTP problem has hundreds of
  them (309 for AGT002+2). The test now reads a set of them
  (`coq.gref.set`), built once per call of prep-problems and put in the
  context (`ho-with-secvars`); the list is still read outside
  prep-problems. On the same 4 problems (main a39f5bf1 then the change,
  3 runs each): prep-problems 1.04-1.21 s -> 0.52-0.57 s (the walk
  `ho-nothing-to-add` 0.20 s -> 0.03 s, the unfolding 0.34-0.37 s ->
  0.09-0.19 s). Ported to prep/elpi/ho.elpi after the prep tool (main
  83bb7c30: `prep-problems` wraps the steps in `ho-with-secvars`): against
  that main (all the changes of this section), make gives the same output
  on the 25 files it rebuilds (one Elpi warning fewer in MesonNano*.v),
  the 7 problems give byte-identical outputs with both tactics, user time
  (CPU 6, 3 runs alternated, load 6.7-8.1): AGT002+2 12.00 11.92 11.60 ->
  11.14 10.74 10.81 s, AGT004+2 10.27 10.21 10.23 -> 9.46 9.27 9.33 s,
  AGT015+1 7.80 7.43 7.60 -> 6.74 6.64 6.83 s, AGT017+1 7.63 7.40 7.71 ->
  6.83 6.84 6.74 s.
- **`rq-abstract`: the type of the head computed once** (rocq-terms.elpi,
  kept). prep2 added `rq-non-dependent` (a symbol has a non-dependent
  type), which type-checked the head applied to the arguments already
  read at each argument, on top of the type check of the argument
  itself. Now the type of the head is computed once and walked: the
  domain of each product is compared with the domains (`coq.unify-eq`),
  the codomain tested for dependency. The gain is smaller than the 0.6 s
  estimated before (by counting calls): rq-rf 2.71 -> 2.84 s on AGT002+2,
  2.78 -> 2.82 s on AGT004+2, 2.45 -> 2.17 s on AGT015+1, 2.39 -> 2.12 s
  on AGT017+1 (means of 3 runs, CPU 6): within noise on the first two.
  A first try that also read "is a proposition" (`prep-is-prop`) from
  the shape of the term (a product whose codomain is a proposition, a
  global whose type ends in Prop) instead of Rocq's type checker lost
  tests/NanoHO.v `ho_negb` (nano: no proof found): the type checker also
  fills the holes of the instances being built by the monomorphisation,
  which the shape test does not. Dropped.
- Both changes together, against main a39f5bf1: the tests (11 test files
  rebuilt by make, the Elpi bundles touched in both trees) give the same
  output; MesonNano.v, MesonNanoI.v, MesonNanoIKripke.v give the same
  output but one Elpi warning fewer (the linear variable of the removed
  `rq-non-dependent`); the 7 problems AGT002+2, AGT004+2, AGT015+1,
  AGT017+1, KRS137+1, SYJ018+1, SYJ001+1.015 give byte-identical outputs
  (printed proof term, Print Assumptions) with nanoi and nanoi_kripke.
  User time, CPU 6, 3 runs alternated (load 6.6-7.0 from other jobs):
  AGT002+2 11.90 11.79 11.73 -> 11.07 10.84 10.93 s, AGT004+2 10.55 10.32
  10.43 -> 9.61 9.37 9.45 s, AGT015+1 7.83 7.77 7.76 -> 7.20 7.07 6.95 s,
  AGT017+1 7.94 7.87 7.84 -> 6.97 7.11 7.04 s. The 153 ILTP first-order
  problems, a39f5bf1 then the change (9bc88f5f), one run each, CPU 6:
  nanoi 153/153 both, all closed, sum 324.6 -> 318.4 s; nanoi_kripke
  153/153 both, the same axioms, sum 468.4 -> 464.3 s; no problem over
  1 s moved by more than 15 %.

- **A cut in `beta-app H [] H`** (nanoi-rebuild.elpi, kept). Without it
  `beta-app` has two equal solutions for a constant (the last clause
  `coq.mk-app H [] T` gives H again), so a failure after it re-ran the
  same subproof search; on the sharing branch KRS137+1 did 5298 instance
  steps instead of 186. On origin/main cbce80a6, with and without the
  cut (core 7, one run each): AGT002+2, AGT004+2, AGT015+1, AGT017+1,
  KRS137+1, SYJ018+1, SYJ001+1.015 give the same instance steps (0, 4,
  6, 6, 72, 0, 382), the same output (printed proof term and Print
  Assumptions, byte for byte) and the same user time within 2 %; the 7
  rebuilt files of make give the same output. On the 153 ILTP
  first-order problems (CPU 6) one problem moved: SYJ004+1.006, 1.62 s
  (3 runs: 1.60, 1.63, 1.63) -> 0.69 s (0.67, 0.69, 0.70), the same
  instance steps (25) and a byte-identical output: the duplicate
  solutions re-ran the search of an existential witness (rule `choice`,
  `rterm` of the same witness) after a failed sub-proof. The other predicates of the
  Elpi files of nano, nanoi, nanoi_kripke, meson and prep with a clause
  whose inputs are all variables after a clause without cut (an awk
  scan, then read by hand): the search predicates (nano, nanoi `close`,
  `ext`, `first-start`, rebuild `search`, IMesonConn `target`, `cover`)
  are choices on purpose; `mark` (toicheck.elpi:307), `ground-cert`
  (toficheck.elpi:264) and `cong-axioms` (MesonFO.v) have a catch-all
  reached only when what follows fails (the certificate check, or every
  meson try, whose last one stops the tactic with coq.ltac.fail): each
  now has a cut after its first solution (a functional predicate has one
  solution). Checked against origin/main cbce80a6: make of the 19 files
  that depend on them (tests, bench/FOExamples, Anomalies, BootFixes,
  RwMeson) gives the same output; the 7 problems above with nanoi and
  with nanoi_kripke give byte-identical outputs (printed proof term and
  Print Assumptions). The 153 ILTP first-order problems, origin/main then
  the branch (all its commits), one run each, CPU 6: nanoi 153/153 both,
  all closed, sum 355.5 -> 348.8 s; nanoi_kripke 153/153 both, the same
  axioms (classic), sum 457.6 -> 453.8 s; no problem over 1 s changed by
  more than 15 % except SYJ004+1.006 (above).

- **Binding an output variable walks the term bound.** Elpi checks the
  term against the variable it binds (occurs check), so binding an
  output costs the size of the term. A table or list returned through
  every call (input `T0`, output `T`, most often `T = T0`) is walked at
  every call: quadratic. Measured with the elpi binary (Elpi 4.1.1) on a
  list of 10000 integers: passing it as input through 10000 calls,
  0.03 s; returning it as output through 10000 calls in one clause,
  0.04 s; binding the caller's output to it at each of 10000 calls,
  9.8 s. In nanoi on AGT002+2 (origin/main c1199db8, pinned, wall-clock
  timers inside the tactic): the reification `rq-rf` took 3.3 s of the
  14 s (the symbol tables returned at each of the 1107 atoms and 3912
  term nodes), and `kinds` (nanoi-rebuild.elpi) 2.8 s for 1316 formula
  nodes: the same walk over the same formula takes 0.003 s with no
  accumulator, 0.08 s with a list of integers, 2.8 s with the list of
  (position, kind) pairs. Returning an output bound to a small term
  (an integer, a fresh variable) costs nothing.
- **The tables of `rq-rf` as inputs** (rocq-terms.elpi, kept). The
  tables are open structures filled in place: a search tree from the
  symbols to their numbers (`cmp_term`) and the list of the symbols in
  order; only a small state (the number of symbols, the unbound tail of
  the list) is returned. The search by conversion of a new symbol skips
  the symbols whose head is another rigid constant (no body, `whd`
  leaves it: section variables, axioms, opaque constants; hypotheses
  without body); `coq.env.const` is not called on a section variable
  (an anomaly "index out of bounds" in Rocq-Elpi 3.7). Same numbers, same
  order of the symbols: tests/*.v outputs unchanged (make -j1 logs equal
  up to paths and line numbers), Print Assumptions unchanged.
  User time, core 7 (shared with another agent's runs), one problem per
  process, 4 GB, origin/main cbce80a6 then the branch alternated: AGT002+2
  15.30 -> 14.32 s, AGT004+2 13.81 -> 13.23 s, AGT015+1 8.86 -> 8.56 s,
  AGT017+1 9.38 -> 8.28 s; the 153 ILTP first-order problems (rocqfo
  statements): 153/153 both, all closed, sum 355.6 -> 351.2 s, median
  0.89 s both, no problem over 1 s changed by more than 15 %. Before
  prep2 (base c1199db8): 153/153, sum 342.1 -> 338.0 s. The gain is
  smaller than the 3 s measured in rq-rf: what is left there is not
  measured further (4285 calls to coq.typecheck on the arguments, about
  0.6 s; nanoi's symbols numbered in unary, rebuilt at every term).
  Three intermediate versions were slower or no faster, measured on
  AGT002+2 and AGT004+2: open lists walked for every lookup (+0.5 s),
  a `std.map` threaded as input and output (-0.1 s), only the new
  symbols returned (+1.8 s: the lists of new symbols, appended at every
  connective, are returned and walked).

## Preprocessor (prep/)

- **meson with the preprocessor** (branch meson-prep, MESON-PREP.md).
  `meson [..]` calls `prep-problems` from one place (MesonFO.v), after the
  problem as given and only when meson finds no proof of it; the first
  two steps, not the type encoding (meson is many-sorted already). Kept. Tried
  on the way:
  - the preprocessor called before the first search, as nano does
    (`prep-problems`, then `prep-first-slice` on the problem as given and
    the slices; after the merge with main's prep2): every goal meson
    proves paid for it, 0.1 to 0.2 s (tests/NanoDev.v, 9 lemmas proved,
    user time, 3 runs alternated with main, one core: `last_rcons` 0.81
    s on main, 1.00 s, 0.90 s with `noprep` (means); `all_predT` 1.20 / 1.36 /
    1.21 s). Now `prep-problems` is called only when the problem as given
    fails (`meson-prep`); when it gives no slice that differs, the
    problem as given is tried again for its failure message. Measured
    (the 22 lemmas of tests/NanoDev.v proved on main, user time, 3 runs
    alternated with main on one core): from 0.92 to 1.03 times main's
    time; the outcomes on the 42 lemmas are those of the eager version.
  - not tried, decided: prep only (without the problem as given) could
    lose goals where a given polymorphic lemma does better than its
    instances, and would change the proofs meson already finds;
  - importing eqtype in MesonFO.v (needed by prep/ho.elpi) made meson
    fail on goals it proved (`meson_catA`, tests/NanoMono.v): eqtype has
    its own `eq_refl` and `eq_sym`, read instead of Rocq's in the
    equality axioms. Fixed by writing `Logic.eq_refl` etc.;
  - a quiet failure (a slice that is not the last one) made meson build
    and run its searches again on backtracking: 171 searches instead of
    8 on `has_rcons`, more than 2 min. Fixed by a cut before the
    searches (`solve-hs`); the outputs of the tests did not change;
  - the hypotheses of the context are not preprocessed (no goal of the
    development set has a premise, so this was not measured).
  Results: tests/NanoDev.v (42 lemmas, the facts of nano replaced by the
  same facts for `meson [..]`, default budget 5000, one process per
  lemma, outcomes decided by the step budget; a 900 s guard was never
  reached): 22 proved before, 23
  after (`rot0` gained, none lost). Most failures are chains of
  rewrites, beyond meson's equality reasoning within the budget; the
  preprocessor does not change that. The 5 ms clock of `unify-atom`
  (MesonFO.v) does not decide outcomes: it only chooses which failures
  of Rocq's unification are cached, the cache is keyed by the problem up
  to renaming, and the step is counted before the cache is read; so it
  was left as it is.
  - **When the preprocessor runs: the tag `prep M`** (`never`, `fallback`,
    `last`, `first`; MESON-PREP.md). A failing call runs the searches up
    to three times plus the preprocessor, and `rw_meson`, which tries
    meson on the goal as given before rewriting, paid it in that first
    attempt too (rw1 of bench/RwMeson.v, a goal it proves after
    rewriting: 2.6 s on main, 5.5 s). An ad-hoc `noprep` on rw_meson's
    first attempt was refused (user decision, 26 December); instead one
    setting, a fact as `deadline`: `prep fallback` calls the preprocessor
    after each failed problem as given, `last` (the default) only in the
    last attempt of a tactic (rw_meson marks its first attempt with the
    tag `early`), `first` before the first search (the eager version
    above), `never` (`noprep`) not at all. Measured (CPU 5, 3 runs,
    means, main / `last` / `fallback`):
    - tests/NanoDev.v with `meson [..]` (42 lemmas, user time): proved
      22 / 23 / 23 in each run (`rot0` gained); the 22 lemmas proved on
      main 53.8 / 53.8 / 54.0 s in all (each from 0.96 to 1.04 times
      main); the 19 failures 1.7 to 3.8 times main (`mem_last` 5.1 /
      19.4 / 19.8 s; for `meson [..]` alone, `last` is `fallback`);
    - bench/RwMeson.v (-time): rw1 2.56 / 2.54 / 5.56 s, file 6.6 / 6.6 /
      9.2 s;
    - bench/FOExamples.v (-time): the `Fail meson` lines about 2 times
      (`noviews [@eqP]` 1.25 / 3.27 / 3.23 s), file 14.1 / 21.7 / 21.5 s;
      the proved goals the same;
    - ILTP (imeson, which does not call the preprocessor), the 72
      problems proved on main (T=3): 72 / 72 ok, 26.0 / 24.7 s in all
      (one run; each from 0.80 to 1.19 times main, under 1 s).
- **Merge of the two preprocessor branches** (prep-mono2 and
  prep-types2 into prep2, December 2026). One version kept of each
  duplicated piece; dev sets at step budget 20000, one process per
  lemma (tests/NanoDev.v, 42 lemmas, nano; tests/dev/PrepDev.v, 35
  lemmas):
  - *Definition unfolding*, written twice (`prep-unfold` in ho.elpi on
    the goal and the facts, `ts-unfold` in types.elpi at the reading of
    the goal). Kept: `prep-unfold`, run once by the preprocessor before
    any prover, with the wider rule of `ts-unfold` (an atom is unfolded
    when its normal form is a connective, a quantifier or an equality,
    so `is_true b` is read `b = true`; `let`s replaced by their values).
    `ts-unfold`, `ts-zeta`, `ts-formula` removed.
  - *`is_true` kept as an atom or read `b = true`.* A first version
    kept it as an atom by mistake (the quotation `{{ eq }}` did not match
    `@eq`): NanoDev 37, PrepDev nano 32 (`mem_take`, `mem_drop` lost
    against prep-types2's 34). Read as `b = true` (so the equality axioms
    apply to the booleans): NanoDev 37, PrepDev nano 34. Kept: `b = true`.
  - *Explicit application*, written twice (`prep_app` in ho.elpi, a
    Rocq-level rewriting of the formulas by the preprocessor; hAPP in
    rocq-terms.elpi, in the reader of the provers). Without hAPP: NanoDev
    37, PrepDev nano 34, nanoi_kripke 7, all tests/*.v pass (including
    `hol_app`). Kept: `prep_app` (in the preprocessor, prover-independent,
    a plain Rocq term); hAPP removed.
  - *Types of bound variables unfolded* (`pred T` read `T -> bool`,
    ho.elpi, written for the universe limit of the old table of the
    sorts). The table is now a match, any universe: without the
    unfolding, the same counts (NanoDev 37, PrepDev nano 34,
    nanoi_kripke 7). Removed.
  - *Which facts for nanoi.* With the merge, nanoi got the last slice
    (helper facts and equations of definitions) and the equality axioms
    of prep-types2: `prep_revK_two_i` of tests/NanoPrep.v ran more than
    10 minutes (stopped). Now every prover tries the slices in order
    (`prep-first-slice`): the facts alone first, then with the helper
    facts and equations; tests/NanoPrep.v passes again.
  - Two copies of the beta-reducing application (`ts-beta`, `ho-beta`)
    made one (`prep-beta`, mono.elpi).
  - Result of the merge: NanoDev nano 8 (main) / 33 (prep-mono2) / 32
    (prep-types2) / 37 (merged); PrepDev nano 7 / 26 / 34 /
    34; nanoi 5 / 5 / 7 / 5 proved of the 30 run in 30 minutes (stopped; the
    same results as before the slowdown fix on these 30, where the
    last 5 gave 2 more); rocqfo: the 153 ILTP problems proved
    by nanoi and by nanoi_kripke (nanoi closed, nanoi_kripke `classic`
    only, as on main); nanoi_kripke 5 / 5 / 7
    / 7.
- **Internal errors on the monoid laws** (held-out evaluation set of
  branch prep-eval, bigop.v `mul1m`, `mulm1`, `mul0m`, `mulm0`,
  `mulmDl`, `addmA`, ..., measured on prep-types2): the reader
  abstracted `idm` in `Monoid.Law.sort T idm mul x y` although the type
  of `mul` depends on it, giving a symbol of dependent type that the
  tables (`ts-rtable-s`, `ts-xrs`) could not build. Fixed generically in
  rocq-terms.elpi: an argument on which the types of the next ones
  depend is not abstracted (`rq-non-dependent`). A first version
  tested the dependence with the pattern `B = (_\ _)`, which also
  matches a dependent codomain (an Elpi `_` under a binder may use it):
  the goals failed with "not a first-order term: s idm x". The test now
  applies the codomain to a fresh variable (`pi x\ B x = C`). Measured
  on 29006e82 with one library fact each, budget 20000: `mul1m`,
  `mulm1`, `mul0m`, `mulm0` proved by nano, nanoi and nanoi_kripke,
  `mulmDl` by nanoi_kripke (nano and nanoi not measured, run
  interrupted), `addmA` by nanoi_kripke only (nano, nanoi: no proof
  found). Not tuned further on the evaluation set.
- **Merged preprocessor slow on a large problem** (rocqfo, nanoi,
  ILTP `AGT002+2`, a 90 KB first-order formula; measured on this one
  problem, one process on core 4): more than 4 minutes after the merge
  (stopped by rocqfo at 269 s), 32 s with prep-types2. Timed step by
  step: the search for the helper facts collected every closed subterm
  of the goal (more than 10 minutes alone). Now only the symbols are
  collected (the helpers are chosen by their head symbol, so the same
  helpers): 41 s. Moving the binder check of `ho-add` after the
  membership test changed nothing (dropped). The equations of the
  definitions and the helpers were still 7 s of walks on a problem with
  no definition: a quick test now skips them when no symbol has a body
  or is boolean (`ho-nothing-to-add`): 32.8 s and 614 MB, as prep-types2
  (32.4 s, 593 MB). A first version of the test used
  `coq.env.term-dependencies`, which raises Not_found on the variables
  of the goal (tests/Nano.v): replaced by a plain walk, which looks up
  the section variables once (looked up at each occurrence, the walk
  took 2.5 s; now 0.5 s). Turning off the dependence test of the reader
  (`rq-non-dependent`) changed nothing (33.3 s against 33.9 s): kept.
- **Monotonicity inference of Claessen, Lillieström and Smallbone.** Not
  implemented: equality is an axiomatised predicate here, not built in,
  so the inference would call every sort monotone. Guards are erased
  instead on the sorts with a known element (an element of the context,
  a constant, or a function of the goal applied to known elements).
- **No guard on positively quantified variables.** Proved sound, then
  reverted: it removes a hypothesis some proofs need; tests/Nano.v and
  `middle_sort` were no longer proved.
- **Step budget counting only the `close` calls of nanoi.** Did not
  bound the run time; the budget now also counts the `tunify` calls.
- **Two step budgets.** Both preprocessor agents added one
  (`nano-max-steps`, `nano-budget`); `nano-budget` / `rb-budget` kept.
- **Holes tried before knowing the type parameters** (prep/mono.elpi).
  Trying a lemma with holes filled them by mistake: out of memory on
  `last_rcons`, `mem_last`, and an anomaly "Uncaught exception
  Not_found". Now the parameters are found on the statement first.
- **The 3 goals refused by nanoi in tests/NanoITypes.v** (`empty_sort`,
  `drinker2`, `em2`). Not a bug: they are false when a sort is empty or
  intuitionistically.
- **Results on the development sets** (mathcomp seq.v and ssrnat.v
  lemmas with earlier library lemmas as facts, frozen before the work,
  budget 20000; the code was tuned on them, so these are not an
  evaluation): tests/NanoDev.v, 42 lemmas, nano 8 -> 33; tests/dev/PrepDev.v,
  35 lemmas, nano 7 -> 34, nanoi 5 -> 7, nanoi_kripke 5 -> 7.

## Simplification of the provers (branch prover-clean)

- **nanoi without its propositional route, second try** (0e3ae87a,
  kept). The cause of the first try's losses was known (rebuilding a
  proof term is much slower than the reflective check `icheckp` on
  SYJ205, SYJ202), so propositional goals keep `icheckp`; what goes is
  the separate reification: nanoi's propositional reifier (`ni-rf`,
  `patom`, its table) is replaced by the tactics' common one (`rq-rf`, an
  atom is a symbol without argument), and the choice is "the goal has a
  quantifier" (`rb-find-domain`). The propositional checker itself
  stays. Measured with main and the branch alternated on core 7, user
  time, 4 GB, one problem per process: the 6 problems the first try
  lost or slowed (SYJ202+1.004, .005, SYJ205+1.012, .013, .014, .020):
  same outcome, user time within 3 %; then the 21 propositional
  problems: 21/21 both, median 1.37 / 1.34 s, sum 207 / 205 s; the 153
  first-order problems: 153/153 both, median 0.87 / 0.86 s, sum 340 /
  339 s; no problem differs by more than 15 %; McNemar 0 to 0;
  `Print Assumptions` closed everywhere. nanoi_kripke not rerun: it
  does not load MesonNanoI.v, the only file changed. A first full run of
  the 21 + 153 with wall-clock times (main then the branch, rocqfo.sh)
  showed the branch 1.6x slower on the 153 while its first-order code
  was unchanged: the load rose to 13 during the second half;
  discarded, replaced by the alternated user-time runs.
- **nanoi without its propositional route, first try** (propositional goals through
  the first-order route). Reverted: on the 21 ILTP propositional
  problems, 21 -> 16 proved, none gained (exact McNemar p = 0.0625);
  SYJ205+1.012, .013, .014, .020 went from 2.6-4.1 s to not finished at
  300 s; SYJ202+1.005 from 59 s to a failure at 135 s and 3.3 GB. On the
  153 first-order problems no change (153/153).
- **One route for one sort and several sorts.** For nano (commit
  a126140b, reverted): tests/*.v outputs unchanged, but slower. On the
  first 11 of the 153 ILTP first-order problems (statements of rocqfo
  with the tactic nano, main then the branch alternated on core 7, 4 GB):
  11/11 proved by both; user time +25 % on the five largest (AGT002+2
  15.3 -> 19.2 s, AGT004+2 15.2 -> 19.2 s, AGT015+1 12.7 -> 16.3 s,
  AGT017+1 12.9 -> 16.4 s, ALG200+1 7.3 -> 8.7 s), +5 to 10 % on the six
  small ones (1.2 -> 1.3 s), memory +5 to 10 % on the large ones (803 ->
  881 MB). Cause: in the sum of the sorts every symbol reads its
  arguments through `cast` and the domain is `{i & S i}`: larger terms
  for the conversion and `fcheck`. A first parallel run (main on core 4
  or 6, the branch on 5 or 7 at the same time) gave main 2x slower even
  on trivial problems: interference between the two runs, discarded.
  For nanoi, first try (commit 2127b487, reverted by 9b3b695e): every
  first-order goal read in the sum of its types, one type included
  (`ts-nanoi-fo`), the elements of the types known in the context made
  constants of the guarded formula with their typing axioms (without
  them tests/NanoIFO.v failed: `(∀x, p x → q x) → ∃x, p x ∧ q x` with
  `x0 : T` had no witness for `∃`). On the first 7 of the 153 ILTP
  first-order problems (rocqfo, pinned, 4 GB; the run was stopped there,
  the full set would take over 5 h): 7 -> 0 proved. AGT002+2 (16.6 s
  before), AGT004+2 (14.4 s), AGT015+1 (9.6 s), AGT017+1 (9.1 s),
  ALG200+1 (5.6 s) stop at the 3.6 GB memory limit after 110 to 125 s;
  ALG201+1 (5.2 s) and GEJ001+2 (1.5 s) are not finished in 300 s.
  McNemar 7 to 0, exact p = 0.016. The 21 propositional problems: 21/21,
  unchanged (they do not take this route). Cause: nanoi's reading guards
  every quantifier and adds a typing axiom per function symbol even for
  one type with a known element, whereas nano leaves such a type
  unguarded. To be retried once nanoi has nano's light guards (branch
  prep2).
  For nanoi_kripke: not done; the test `shared` (tests/NanoIKripke.v)
  went from about 0.1 s to no proof in 900 s; the choice stays.
- **One reading of `xform` (⊤, ⊥).** Two ways proposed: nano reading ⊤
  and ⊥, or ficheck accepting the two atoms (a change of `nanoik_sound`).
  Neither done: one generic reading `xread qt qb` (MesonXRead.v) defines
  both `nanof` and `fixf`, with one lemma; no statement or certificate
  changed (kept).
- **Symbols numbered once** (removing the name tables). Postponed: the
  type step of prep/ uses the tables; done with the separation of prep/.

## Provers and benchmarks

- **Sharing in nanoi's rebuilt proofs, several-types route: the tables**
  (branch nano-share, second commit). `coq.mk-app` (coq-elpi,
  elpi-reduction.elpi) beta-reduces a `fun` head: applying the rebuilt
  proof P1 to the instances of the symbols substituted a copy of the
  table `Fw ...` (or `guardP ...`) at every occurrence of a function
  (predicate) symbol of P1, inside every let of the term table too. Now
  the two tables are named once by lets and P1 is applied to the
  instances as a redex. On ltn_pmod / modnMm / modnDm of tests/eval
  (cbce80a6 base, CPU 2, 3 runs, user s): Qed 43.1-44.1 / 39.0-39.9 /
  39.2-39.5 on main, 12.4-12.7 / 7.0-7.1 / 7.1-7.2 with the term table
  alone, 1.37-1.43 / 1.13-1.21 / 1.12-1.15 with the tables named; nodes
  of the rebuilt proof as written 92,805 / 116,932 -> 43,640 / 37,930
  -> 4,265 / 2,749; sort variables after the tactic (`α` lines of Show
  Universes) 9,074 / 8,723 -> 5,276 / 4,254 -> 2,240 / 2,263.
- **Sharing in nanoi's rebuilt proofs: the term table** (branch
  nano-share, first commit, December 26). nanoi's values are DAGs
  (SYJ018+1: x(k+1) = f(x_k, x_k)); the rebuild copied them as trees in
  Elpi and in the proof term. The terms of the certificate are now
  hash-consed in a numbered table and each one is named once per branch
  by a `let` (bind-ents); atoms are compared modulo these lets
  (`rb-same`, one level unfolded where the terms differ), as main
  compared the unfolded terms with `==` (`==` alone loses KRS137+1).
  Bugs on the way, all found by measuring: `std.mem!` is
  `func mem! list A, A ->` (both arguments inputs), so
  `std.mem! Ms (mt I X D)` never binds X and every name lookup failed
  (tests/NanoPrep.v not rebuilt); `beta-app H [] H.` without cut gives
  each let of a constant two solutions, and since bind-ents calls the
  rest of the search as its continuation the whole saturation was rerun
  on backtracking (KRS137+1: 628 saturations instead of main's 31; with
  the cut, exactly main's counts). The same uncut clause in main
  duplicates the witnesses of `choice` (2^k tries for k constants in a
  witness; not measured). `kinds` threaded its position list as an
  accumulator, which Elpi walks at each binding of the output (3.3 s on
  AGT002+2); as a difference list 0.01 s. A `std.map` by position
  instead costs 18.7 s there (the same walk at each `std.map.add`), so
  the list and `std.lookup` stay (0.25 s). SYJ001+1.015 and
  SYJ002+1.019 (no let used) were 1.4 times slower than main: the
  candidates of each γ hypothesis were computed twice per saturation
  (one `findall` for the naming, one in `instances`), now once; and the
  state of a δ node was built by a call under the `pi` (`{open-eig ..
  x S}`), 752 M minor words against 509 M when built in the clause head
  (SYJ002+1.019); the cause inside Elpi is not located. Checks (the
  three commits on cbce80a6): make from clean, outputs of tests/*.v
  identical to main; the 153 ILTP first-order problems of rocqfo.sh,
  main and branch alternated per problem (CPU 2, user s, one run):
  153/153 proved and closed both, sum 249.9 -> 216.9, median 0.59 ->
  0.58; none slower by more than 20 % and 0.5 s; faster: SYJ018+1
  15.3 -> 4.0, AGT002+2 13.2 -> 8.7, AGT004+2 12.6 -> 7.8, ALG200+1
  5.9 -> 2.9.
- **The several-types route closed by vm_cast_no_check** (8b0f81a8, on
  main). The two conversions between the rebuilt proof and nanois_sound
  were done by refine (default conversion). Now `vm_cast_no_check`
  (Ltac nanoi_vm_close); the type of the rebuilt proof is inferred
  first (`coq.typecheck H _`) because the cast does not elaborate it and
  its universe constraints are needed at Qed (tests/NanoITypes.v
  sorts_ex failed without). On ltn_pmod, modnMm, modnDm of tests/eval
  (e8661a1f, one run each, core 7): refine 40.0 / 52.6 / 52.2 s -> 0.9 /
  1.4 / 1.3 s, Qed 106.6 / 97.2 / 93.8 s -> 57.5 / 45.8 / 46.8 s (user).
- **Step budgets with doubling (B, 2B, 4B, 8B).** Stopped: on some
  problems the work between two counted steps is unbounded (27 of the
  83 first prop problems for nanoi, 17 of 73 FOF problems for nano, 16
  for nanoCoP), so the budget does not bound the run. To be counted
  before the rerun.
- **nanoi copy fix, first design.** Made NUM301+1 37 % slower; replaced
  by keeping the head and the "way" of an entry apart (pushed).
- **Type encoding, first version.** +76 MB at load because MesonNanoI
  imported MesonNano; fixed with MesonPrep.v.
- **Elpi runtime keeping the sharing of terms** (elpi-sharing 25195da5).
  ALG201+1 from 595 s / 2.6 GB to 6.6 s / 25 MB, but 5-15 % slower on
  ordinary programs; kept as an experiment, not used.
- **Makefile dependency on the generated Elpi files.** The first guess at
  the cause was wrong; the cause is rocqdep: an `Extra Dependency` file
  is found only if its name has no `/` and no `-`.

## Cleaning of meson (branch meson-clean2, 26 December)

Set: incremental make, the 17 tests/*.v, Print Assumptions of the main
theorems, the failure messages (a file of 13 goals); identical to
580acda4 after each kept step. No benchmark.

- **The formula `fm` in meson.db with its constants `tt`, `ff`** (as in
  IMeson.v). Failed to build: in meson.db `tt` overloads the booleans,
  and Elpi rejects `M = tt` in MesonFO.v (too many types match). Kept
  with the constants renamed `top`, `bot`.
- **One predicate for "change the conclusion of a statement and its
  proof"** (the first clause of `reading`, `concl-part`, `tmod`).
  Not done: three two-line clauses would become a helper and three
  wrappers, no simpler to read.
- Kept: `goal-premises`, `atom-lists`, `decidable-atoms`, `read-fm`,
  `with-budget`, `search-failed Who`, one `meson_close`, `head-args`
  and `std.mem` instead of copies, interface comments.
- **Settings as facts** (after the merge of meson-prep into main, the
  user's proposal 1 of CLEANING.md). Each tag is one fact assumed by
  `with-tags` (`budget B`, `size-limit Z`, `unfolding U`, `no-views`,
  `no-conv`, `no-eq`, `deadline D`, `prep-mode M`, `early-attempt`), a
  fact not assumed has its default as the last clause; one reader
  `read-tags` for all the tags. Gone: the record `settings` of six
  positional fields and the second reader `fact-tags` (time, prep,
  early). A tag given twice: the last counts, as before (the facts are
  put in front as they are read). Checked: incremental make, outputs of
  the recompiled files identical to the merge a588f0af but one Elpi lint
  line in MesonReify.v's output ("skipping static analysis of flexible
  rule: Fs", for `Fs ==> P`, the same lint as in prep/ho.elpi);
  Print Assumptions unchanged; the failure messages of meson,
  `meson [..]`, rw_meson, imeson, imeson_conn on 25 calls (no proof,
  budget, time, unknown tag, wrong prep mode, tags given twice, all tags
  together) identical to a588f0af. No benchmark: the searches are not
  changed.
