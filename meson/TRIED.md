# What was tried

A record of the attempts on meson, nano, nanoi, nanoi_kripke and the
preprocessor (prep/): what was tried, what happened, what was kept.
Newest first. Each figure names the set it was measured on.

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
