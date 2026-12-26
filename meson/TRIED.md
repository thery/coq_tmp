# What was tried

A record of the attempts on meson, nano, nanoi, nanoi_kripke and the
preprocessor (prep/): what was tried, what happened, what was kept.
Newest first. Each figure names the set it was measured on.

## Preprocessor (prep/)

- **Explicit application written twice.** The polymorphism work added
  `prep_app` (prep/ho.elpi) and the type work added hAPP
  (rocq-terms.elpi), both after Meng and Paulson. Definition unfolding was
  also written twice (ho.elpi, types.elpi). Being merged into one version
  (branch prep2, December 2026).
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

- **nanoi without its propositional route** (propositional goals through
  the first-order route). Reverted: on the 21 ILTP propositional
  problems, 21 -> 16 proved, none gained (exact McNemar p = 0.0625);
  SYJ205+1.012, .013, .014, .020 went from 2.6-4.1 s to not finished at
  300 s; SYJ202+1.005 from 59 s to a failure at 135 s and 3.3 GB. On the
  153 first-order problems no change (153/153).
- **One route for one sort and several sorts.** Kept for nano and nanoi.
  Not for nanoi_kripke: the test `shared` (tests/NanoIKripke.v) went
  from about 0.1 s to no proof in 900 s; the choice stays
  (`kr-sorted-goal`).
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
