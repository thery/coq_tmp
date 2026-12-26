# Handover: prep-tool migration (branch prep-tool, worktree .wt-prep-tool2)

Task: prep/DESIGN-TOOL.md, section 6 (protocol 6.1, steps M1-M7).

## Done

- Step 0, commit 8163150e: open set meson/tests/eval from 52bda4bf (and
  its README paragraph).  tests/eval/run.sh now also prints atoms and
  proof nodes (PREP-SIZE) and takes the load paths from the `-R` lines of
  _RocqProject; tests/dev/run.sh takes its scratch directory from `WORK`
  (it wrote to /tmp before).
- Baseline, commit 56ed191e, meson/tests/eval/baseline/: nano 22 proved,
  16 failed, 10 errors; nanoi_kripke 14, 24, 10 (budget 20000, CPU 5).
  The run uses a frozen copy of the built tree,
  ~/claudeExp/prep-tool-work/base/meson (keep it until the baseline is
  complete); runner script ~/claudeExp/prep-tool-work/job.sh
  (`MDIR=<tree> job.sh LABEL eval|dev|nanodev|rocqfo TACTIC`, results in
  ~/claudeExp/prep-tool-work/res/).
- M1, commit "M1 (WIP, not yet checked with the server)":
  - meson/prep/{ho,mono,types}.elpi -> prep/elpi/, meson/prep/Prep.v ->
    prep/theories/Prep.v (logical name Prep.theories.Prep),
    DESIGN-TOOL.md -> prep/; prep/_RocqProject (`-R . Prep`),
    prep/Makefile, prep/.gitignore.
  - meson/_RocqProject: `-R ../prep Prep`, prep/Prep.v removed;
    meson/Makefile: target `prep` (`make -C ../prep`) before the rest, the
    cat rules read `$(PREP)/elpi/*.elpi`.
  - `From Prep Require Export Prep` (MesonNano.v, MesonNanoI.v,
    MesonNanoIKripke.v); `From Prep.elpi Extra Dependency "mono.elpi"`
    (MesonFO.v).
  - Scripts: nanobench/rocqfo.sh, rocqi.sh, tests/eval/tc.sh get the
    Prep load path.
  - Comments: prep/X.elpi -> prep/elpi/X.elpi (history files TRIED.md,
    CLEANING.md, RESULTS.md left as they are).
  - Docs: prep/README.md (the preprocessor section moved from
    meson/README.md, links fixed), meson/README.md keeps a summary and a
    link, an entry in the top README, status line of DESIGN-TOOL.md.
  - `make` in meson/ passes (2 min, all tests/*.v).

## Why it stopped

The server of the previous agent had no Prep load path (`Print LoadPath
Prep.` empty): prep/ did not exist when it started.  It could not open
any file that loads the nano tactics after M1.

## To do next

1. With the new server: open meson/tests/NanoPrep.v, check that it loads
   (if `Prep.theories` is still not bound, the server binds only the
   folders present at its start: they all exist now).
2. Finish the baseline in the frozen tree (one job at a time):
   `MDIR=~/claudeExp/prep-tool-work/base/meson job.sh base eval nanoi`
   (slow: the first lemma took more than 15 min of wall time with nothing
   else printed; RESULTS.md gives 27.8 to 192 s CPU per proved lemma, the
   failures not timed; time it and ask before going over an hour), then
   `dev nano`, `dev nanoi_kripke`, `dev nanoi` (about 40 min),
   `nanodev`, `rocqfo nanoi`, `rocqfo nanoi_kripke` (rocqfo.sh in the
   frozen tree has no Prep path: correct there, it is before M1).
3. M1 test: the same runs on the worktree (label m1), compare per lemma
   (result, steps, atoms, nodes); then remove "WIP" in a follow-up
   commit with the results.
4. M2-M7 as in DESIGN-TOOL.md.  Notes for M2 from reading the code:
   the order of the helper facts must stay bools (table order), then
   eqP per eqType (order of ho-eq-types: a fold over the symbols
   prepending the new ones), then bool_ext; with a `prep-helper` table
   that means the profile clauses in the order true, false, andb, orb,
   negb, implb, `@eq_op E` -> eqP, bool -> ext, `@eq_op _` -> ext, the
   instances of one clause collected by a fold over the symbols
   (prepending), and duplicates removed keeping the first.  The steps
   1-6 of the design are already in this order in `prep-problems`.
