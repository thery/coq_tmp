# Cleaning of the Elpi code of nano, nanoi, nanobench, nanocheck (23 December 2026)

Branch `meson-elpiclean` (from `meson-unified`, current `meson-unified`
merged in before the final checks). Two steps.

## Step 2 of the cleaning plan: one nano

- `meson-nanoi` merged: nanoi (`nanoi-core.elpi`, `nanoi.elpi`,
  `nanoi-search.elpi`: the split layout of nano), `toicheck.elpi`, the
  tests (`problems-i.elpi`, `testi*.elpi`, `testi.sh`, `icheck-test.elpi`,
  `tunify-test.elpi`) and `doc/nanoi.typ` join `nano/`. The old
  single-file `nano.elpi` that `meson-nanoi` carried is dropped (the merge
  keeps the split nano of this line; only README.md conflicted).
- One bench directory, `nanobench/`: `nano/benchi/` moved there as
  `benchi.elpi`, `benchi-search.elpi`, `runi.sh`, `rocqi.sh`,
  `results/nanoi-*.txt`, `lists/iltp-fo-sample.list`. One copy of
  `iltp-fo.list`, `iltp-prop.list` (the two copies were identical) and
  of `summary.sh` (`runi.sh` now writes the columns of `run.sh`, the stage
  last). `runi.sh SEARCH=1` really switches to `benchi-search.elpi` now
  (its sed edited line 1, a comment).
- One TPTP translator, `nanobench/tptp.ml` + `tptp2elpi.ml`, with `-i`
  for nanoi; nanoi's copy is dropped. Comparison: nanobench/README.md,
  "One translator" (274 propositional problems: same files; first order:
  718 problems with includes get another formula, Otten's nesting of an
  included file).

## Step 1: the Elpi style (after the review of an Elpi developer)

Files: nano/ (nano-core, nano, nano-search, nanoi-core, nanoi,
nanoi-search, toicheck, problems, problems-i, test*, icheck-test,
tunify-test), nanobench/ (bench, bench-search, benchi, benchi-search),
nanocheck/ (tofcheck, pelletier, test, bench). The Rocq-Elpi tactic
files of meson are not touched. `kind`/`type` kept (Elpi 3.7.1 rejects
`data`/`symb`; the port to Elpi 4, PORT92-UNIFIED.md, later switched to
`data`/`symb`).

- **Signatures without `i:`/`o:`**: 239 (`pred p i:A, o:B` → `pred p A
  -> B`, `pred p o:A` → `pred p -> A`, `(pred i:A)` → `(pred A)`). Two
  had an input after an output (tofcheck's `num`, `num-kind`: the
  accumulator `Hs0` after the output `I1`); their arguments are
  reordered (`num RX P R I Hs0 I1 Hs`), the calls too.
- **`==>` for `=>`** (rules of harrison-elpi-clean/ELPI4.md): 60
  occurrences. R1 (same reading) everywhere, except two where a cut
  followed the implication, which `==>` would have taken into its scope:
  parentheses added (toicheck `icert`, tofcheck `fcert-syms`). R2: none.
  R4: the conjunction of two hypothetical rules of benchi.elpi `steps`
  became a chain `H1 ==> H2 ==> G`: the list form `[H1, H2] ==> G` is
  refused by Elpi 4.1.1's determinacy check there ("Expected (func),
  Found (pred)").
- **No anonymous predicates as arguments**: 15 replaced.
  - named predicates (each with a signature and a comment):
    `occurs-in` (nano-core; nanoi-core's takes its arguments in the
    other order now), `mark-group`, `add-item` (toicheck), `named`,
    `out-arg`, `with-proof` (pelletier), `out-name` (nanocheck/test),
    `gamma-value`, `group-above`, `out-next` (tofcheck);
  - the start-rule continuations `(s\ start s M C)` (nano, nano-search)
    and `(b\ start b M C)` (nanoi, nanoi-search): `deepen` and `search`
    now take the goal `start M C` (a partial application). nano's start
    rule reads `setting scut` from the context instead of the settings
    list (the same facts: `deepen` puts the settings there); nanoi's
    reads the path limit from `path-limit B`, put in the context by
    `search` (as nano's `limit L`). `deepen` lost its unused matrix
    argument.
- **Lambdas kept** (real binders): `pi x\` in rule bodies (fresh
  eigenvariables: 28 lines), HOAS patterns and data with binders (`bind`,
  `pi-all`, `bind-x`, `bind-v`, the clause `(pi y\ F y)` of the index,
  `bv Q v\ ..`: 9 lines), the route contexts of nano's index `(r\ r)`,
  `(r\ R (step .. r))` (a route with a hole: a term, not a predicate, 2
  lines), hypothetical rules quantified with `pi` (nano-core's `setting`,
  benchi's step counters: 3 lines).

## Generated search (elpi-erase)

`elpi-erase` (branch elpi-erase, 4bdde794; elpi-erase-fix, b8f0eeef, for
nanoi) accepts nano.elpi and, since
the restructuring below, nanoi.elpi.

- nano: `nano.elpi`'s hook typed `stat` (`typeabbrev stat prop`, `type
  extended stat`); `elpi-erase -erase cert,stat nano.elpi` gives the code
  of the hand-made nano-search.elpi up to layout and comments.
  nano-search.elpi is now generated (`make search`, `ELPI_ERASE=...`)
  and committed (running nano-search does not need elpi-erase).
- nanoi (branch nano-erase): the cleaned nanoi.elpi was refused, `solve`
  reading the prefix equations back from the certificate. nanoi.elpi is
  now restructured as elpi-tools/erase/examples/split/nanoi.elpi: `prove`,
  `enter`, `close` return the equations and domains (Otten's PreS, VarS,
  same order) next to the certificate, the final unification uses these
  lists, `solve`, `vars`, `equations` are gone (nanoi.elpi 68 → 56 code
  lines); the way variables of `c-ext` have the type `way-vars`. `make
  search` now also generates nanoi-search.elpi with `-erase
  cert,clause-cert,way-vars` (42 code lines, the hand-made one had 44).
  elpi-erase 4bdde794 cut the `->` of a `pred` signature when it erased
  the first of several outputs (`pred p A -> cert, B` became `pred p A,
  B`: B turned into an input and the generated search proved nothing);
  fixed on coq_tmp branch elpi-erase-fix (b8f0eeef, test
  tests/arrow.elpi), with which nanoi-search.elpi is generated; the
  certificate is the first output of `prove`, `enter`, `close`. Checks, before
  (nanoi-regress 25997015) and after, Elpi 4.1.1: the 46 problems
  (bound 12) same verdicts, closes, candidates and certificates;
  testi.sh and SEARCH=1 testi.sh 46 ok; the 21 propositional ILTP
  problems of nanobench/results/nanoi-rocq-sample21.txt (stage 1,
  SYJ204+1.012 stage 12): same `steps` (closes, candidates), the same
  Rocq file from `rocq` (icheck certificate, byte for byte), and the
  generated search proves all 21 as before; icheck-test.elpi output
  identical. Speed (taskset, 3 runs each, `run` stage 1): nanoi-search
  unchanged (SYJ202+1.005 0.50-0.54 s both, SYJ204+1.011 0.89-1.05 s
  both); nanoi slower, as the lists are now appended during the search
  (on failed branches too) instead of once at the end: SYJ202+1.005
  0.47-0.59 s → 0.53-0.67 s, SYJ204+1.011 0.75-0.78 s → 0.82-0.98 s
  (about +10 %, 3 runs only, load about 5).
- Accumulators (branch nano-erase, 96244565): the equation and domain
  lists are no longer appended in the search; `prove`, `enter`, `close`
  put their equations and domains in front of accumulators passed as
  arguments (QA, XA), `rev-onto` (`:nooc`, builds data) puts the reversed
  domains of a clause in front of one. The equations of a literal come
  before those of the rest of its clause, proved after it: that
  accumulator is a variable, bound when the rest is proved. The search
  predicates keep the occurs check (the convention of nanoi-core.elpi:
  their unification must stay sound). Same checks as above, identical
  (46: verdicts, closes, candidates, certificates; testi.sh and SEARCH=1;
  21 ILTP: steps, Rocq file byte for byte, search verdicts).
  Speed: the 21 proofs, `run` of benchi / benchi-search (std.time of the
  search), `taskset -c 9` (one E-core), versions interleaved, median of 5,
  load 7.5-8.5, milliseconds. full-orig: nanoi at 25997015 (equations
  collected from the certificate by `solve`); full-append: 4bb130c2
  (std.append in the search); full-acc: 96244565; search-hand: the
  hand-made nanoi-search at 25997015; search-acc: the generated one at
  96244565.

| problem | full-orig | full-append | full-acc | search-hand | search-acc |
|---|---|---|---|---|---|
| SYJ104+1 | 0.8 | 0.7 | 0.8 | 0.8 | 0.8 |
| SYJ107+1.002 | 1.8 | 1.6 | 1.7 | 1.8 | 1.9 |
| SYJ107+1.003 | 5.6 | 5.3 | 5.3 | 5.1 | 4.5 |
| SYJ202+1.002 | 2.5 | 2.2 | 2.4 | 2.4 | 2.2 |
| SYJ202+1.004 | 72.9 | 71.6 | 67.6 | 75.7 | 63.0 |
| SYJ202+1.005 | 583.3 | 593.7 | 546.4 | 638.9 | 498.2 |
| SYJ203+1.002 | 90.5 | 82.8 | 78.9 | 89.9 | 81.3 |
| SYJ204+1.006 | 27.9 | 28.9 | 27.0 | 27.4 | 25.2 |
| SYJ204+1.007 | 67.7 | 65.8 | 63.4 | 67.6 | 62.4 |
| SYJ204+1.011 | 1093.2 | 1114.7 | 986.7 | 1384.2 | 1079.5 |
| SYJ204+1.012 | 2197.7 | 2265.2 | 2064.5 | 2823.3 | 2122.2 |
| SYJ205+1.002 | 11.3 | 11.0 | 11.1 | 11.0 | 10.8 |
| SYJ205+1.012 | 212.3 | 213.0 | 214.8 | 216.2 | 214.5 |
| SYJ205+1.013 | 246.1 | 253.9 | 258.4 | 244.3 | 248.3 |
| SYJ205+1.014 | 291.7 | 301.7 | 305.5 | 286.7 | 290.6 |
| SYJ205+1.020 | 667.7 | 679.8 | 693.0 | 679.0 | 675.1 |
| SYJ206+1.001 | 0.7 | 0.7 | 0.7 | 0.7 | 0.7 |
| SYJ206+1.002 | 4.6 | 4.5 | 4.7 | 4.6 | 4.4 |
| SYJ206+1.003 | 37.2 | 38.4 | 37.4 | 37.4 | 35.7 |
| SYN045+1 | 2.4 | 2.4 | 2.1 | 2.1 | 2.0 |
| SYN390+1 | 0.6 | 0.7 | 0.6 | 0.7 | 0.7 |

  On this run the append version costs 1-4 % on the long proofs (the
  +10 % above was 3 runs on a P-core thread at load 5); the accumulators
  remove it and go below the original on the three longest (SYJ202+1.005,
  SYJ204+1.011, SYJ204+1.012: 5-10 %, beyond the spread of the 5 runs)
  and the search alone gains 22-25 % on the same three (the hand-made one
  appended). On the SYJ205 problems the differences are 0-5 % in both
  directions, within or near the spread (SYJ205+1.020 full: 656-682 ms
  orig, 689-710 ms acc).
- The drivers (branch nano-erase): not generated, made thin instead.
  A search driver differs from its full driver by the prover it
  accumulates, the call (`nano F _` / `nano F`) and the commands that
  print a certificate (`show`, `rocq`, `steps`, which redefines `close`
  with its certificate argument). elpi-erase could generate it only with
  three new features: following accumulate chains (it reads one level;
  test.elpi → nano → nano-core is two), renaming the accumulated prover
  (nano → nano-search), and dropping whole commands whose purpose is
  the certificate. Rather than that, what the full and search drivers
  share went to one file: nano/test-driver.elpi (the
  four test drivers: verdict, one, problems), nanobench/bench-driver.elpi
  (run-problem), nanobench/benchi-driver.elpi (schedule, problem-for,
  run). Each driver gives `proves`, the prover call; the search drivers
  are now 7-8 lines: accumulates (prover, problems, shared file) and
  that one clause. The drivers went from 249 lines
  (8 files) to 182 (11 files, the 3 shared ones included). Checks, before (e38d6858)
  and after: test.sh and SEARCH=1 test.sh 58 (57 ok, p38 timeout 60 s),
  the same; testi.sh and SEARCH=1 46 ok, the same; the 46 problems'
  closes, candidates, certificates the same; the 21 ILTP problems:
  benchi `steps`, `rocq` (byte for byte) and benchi-search `run`, the
  same; run.sh (`SET="cut,comp 7"`, 10 s) on the first 12 problems of
  lists/iltp-fo-sample.list in term mode (nanorun, with steps), SEARCH=1
  (nanorun -search) and MODE=file (bench.elpi): the same results, entries
  and steps (11 proved, COM003+1 timeout).

## Checks (before = the merge commit 6b137ea9, after = this branch)

Elpi 4.1.1 (`elpi` of the switch alectryon) and 3.7.1 (switch native),
every run under `nice -n 19`, `ulimit -v 4000000`, cores 4-11.

| check | before (4.1.1 = 3.7.1) | after, 4.1.1 | after, 3.7.1 |
|---|---|---|---|
| nano, 58 problems: verdict, extension steps, certificate (md5) | 57 ok, p38 timeout 60 s | identical | identical |
| nano-search (SEARCH=1), 58 | 57 ok, p38 timeout | identical | identical |
| nanoi, 46 (bound 12): verdict, closes, candidates, certificate | 46 ok | identical | identical |
| testi.sh, testi-search, 46 | 46 ok | identical | identical |
| tunify-test, 10 equations | 10 ok | identical | identical |
| icheck-test.elpi: Rocq file (18 examples) | — | identical text | identical text |
| nanocheck test.elpi: Rocq file (45 examples, p38 none) | — | identical text | identical text |
| nanocheck pelletier.elpi: tests/NanoPelletier.v text | — | identical | identical |
| Elpi warnings, all top files | 7 (3 nano, 4 tofcheck) | the same 7 (line numbers moved) | the same 7 |

Rocq (switch native, Rocq 9.1.1, rocq-elpi 3.4.0 on Elpi 3.7.1): `make`
exit 0, 14 warnings before and after; tests/Nano.v and
tests/NanoPelletier.v (45 proved, p38 stated without proof): output
identical. The nanocheck Rocq file (45 fcheck examples) and the
icheck-test file (18) are accepted.

Rocq 9.2 (switch rocq92-tofix, rocq-elpi 3.7.0 on Elpi 4.1.1): `make`
stops in MesonFCheck.v line 371 ("Cannot apply lemma leq_addl",
mathcomp 2.6), before and after the cleaning, so tests/Nano.v could not be
built there (fixed by the port to Rocq 9.2: PORT92-UNIFIED.md). A scratch file accumulating nanocheck/nano-rocq.elpi in an
`Elpi Command` and running nano on three formulas gives the same
certificates and the same 5 warnings before and after.

Samples on files (the unpacked TPTP v10.0.1 problems of FO-CHECK.md's 140
proofs are no longer on disk, the check was rerun later from the archive:
PORT92-UNIFIED.md, section 4; ILTP v1.1.2 is on disk):

- nanoi, `runi.sh` (10 s, schedule) on the 21 propositional ILTP
  problems of results/nanoi-rocq-sample21.txt: 21 proved (SYJ204+1.012 at
  stage 12, the others at stage 1); `rocqi.sh`: 21/21 accepted by Rocq
  (icheck).
- nano, `run.sh` with `SET="cut,comp 7"` (10 s) on the first 30
  Theorems of lists/iltp-fo-sample.list, before and after: 28 proved, 2
  timeouts, the same extension steps per problem (39,038 in all);
  `nanocheck/rocq.sh`: the 28 certificates translated and accepted by
  Rocq (fcheck).

Speed (nano, the 5 longest of the 58 problems, `taskset -c 8`, old and
new alternated, 5 runs each, Elpi 4.1.1; search = std.time of nano,
process = user + system CPU of the whole run, load and type checking
included; median (min-max), seconds):

| problem | search old | search new | new/old | process old | process new | new/old |
|---|---|---|---|---|---|---|
| p34 | 0.1094 (0.1081-0.1129) | 0.1096 (0.1079-0.1167) | 1.00 | 0.26 (0.26-0.27) | 0.26 (0.26-0.27) | 1.00 |
| p46 | 0.0611 (0.0609-0.0617) | 0.0604 (0.0595-0.0615) | 0.99 | 0.22 (0.21-0.22) | 0.21 (0.21-0.22) | 0.95 |
| p12 | 0.0101 (0.0099-0.0110) | 0.0101 (0.0099-0.0109) | 1.00 | 0.16 (0.16-0.18) | 0.16 (0.16-0.17) | 1.00 |
| p43 | 0.0054 (0.0050-0.0057) | 0.0050 (0.0049-0.0051) | 0.94 | 0.17 (0.16-0.17) | 0.16 (0.16-0.17) | 0.94 |
| p45 | 0.0049 (0.0048-0.0052) | 0.0048 (0.0046-0.0054) | 0.98 | 0.17 (0.16-0.18) | 0.16 (0.16-0.18) | 0.94 |

No change beyond the noise (the times are short: p38 aside, every
problem takes less than 0.12 s of search).

## Cleaning pass of 25 December (branch clean-elpi, Elpi search side)

From nano-complete 1868dcf0. The prover code is unchanged: nano-core,
nano, nanoi-core, nanoi, the two generated -search files, the problems
and the test driver have the same code once comments and blank lines are
removed (so the code counts above stand), and `make search` regenerates
nano-search.elpi and nanoi-search.elpi byte for byte.

- Duplication: benchfi.elpi accumulates benchi-driver.elpi instead of
  repeating its schedule, problem-for and declarations. nanobench/lib.sh,
  sourced by run.sh, runi.sh, rocqi.sh, rocqfo.sh and rocqfi.sh: the opam
  switch, the build of tptp2elpi (copied in three scripts; rocqi.sh and
  rocqfo.sh used a binary left in WORK by another run), the translation of
  a problem for a driver, time and memory of a run, Print Assumptions.
- Dead code: none found (every predicate, constructor and script has a
  caller, the .v files, Makefile and scripts included).
- Comments: no history (measured times, dates, "before"), one-line
  comments where a predicate had none (nanoi-core: next, bound, nat,
  first-start, leaf-in; rocqfo.elpi, tracei.elpi helpers), stale ones
  fixed (rocqi.sh: nanoi_propp_sound; benchi.elpi steps prints STEPS;
  runi.sh usage; nanoi-core gr).
- Not changed: the prove/close/extension/start/deepening clauses (compared
  with Otten's by trace), the test scripts test.sh/testi.sh (another
  branch), the cross-prover sharing of the bench and test drivers (the
  two cores have different types; a shared file would need a Makefile
  change for the Rocq tactics).

Checks, before (1868dcf0) and after (this branch), Elpi 4.1.1, no time
limit deciding an outcome (900 s safety cap, never reached; p38, which
nanoCoP does not prove in 60 s either, left out):

- the 57 + 46 test problems, full and -search provers: same verdicts,
  same counts of closes, connects/candidates and extensions, same
  certificates (byte for byte); test.sh, testi.sh (both modes) and their
  `show` outputs identical;
- nanocheck/test.sh: the 48 certificates translated, same Rocq file;
- the 21 propositional and 153 first-order ILTP sample proofs: same
  `steps` (closes, candidates), same verdict of nanoi-search, the same
  Rocq files from `rocq` (icheck), benchfi `rocq` (ficheck) and rocqfo
  (327 files, byte for byte);
- traces (tracen.elpi of nano-faithful for nano, tracei.elpi for nanoi),
  cut at the stage budget of the pilot (B = 150000): 162 nano stages (the
  164 of nano-faithful's pilot but SEU314+2 and ALG221+2, out of 4 GB in
  both versions) and 49 nanoi stages, identical (md5) before and after;
  their step counts equal those of results/nano-trace-pilot.txt (nano)
  and of the pilot run after the three extension-clause fixes (nanoi).

## Cleaning pass of 25 December, part B (Rocq side, translators, docs)

On nano-complete after the merge of clean-elpi (5cbd79a2).  Theorem
statements and their `Print Assumptions` are unchanged (`classic` for
fcheck_sound, ficheck_sound, ficheck_holds, nanof_sound, nanos_sound,
nanoik_sound; closed for icheckp_fsem, nanoi_propp_sound, fmp_complete,
witness).

- Dead code (Rocq): the Skolem constructor `TSk` of MesonFTerm.v's terms
  (never built: the Skolem terms are entries of the checkers' tables),
  with `tsize`, `tsize_arg` (unused) and what only served it: `tskfree`,
  `fskfree` (a conjunct of `fcheck` and `ficheck`, so both checkers now
  test one thing less), `skfree_sub`, `lit_skfree`, the Skolem-free
  premises of `gsubst_eval`, `gsame_eval`, `gatoms_eval`;
  `icheck_fsem` (IPCFmp.v) and `nanoi_prop_sound` (MesonNanoI.v), used
  nowhere.  Dead code (Elpi): tofcheck's `tsk` term (never built); no
  unused predicate found otherwise (every predicate of the translators,
  the tactics and the drivers has a caller).
- One copy (Rocq): MesonFICheck.v had its own `gterm`, `genc`, `oseq`,
  identical to MesonFCheck.v's, which it imports: removed.  The path
  predicate `onw` with `onw_rcons`, `onw_cat` is one section of
  MesonFCheck.v, over the step predicate of each checker.
- One copy (translators): nano/fform.elpi holds what tofcheck.elpi and
  toficheck.elpi both defined (the checkers' formulas, the tree: `at`,
  `child`, `kind-of`, `pref`; `var-index`, `add-name`; the printing of
  terms and formulas).  toficheck now prints by `out` as tofcheck does,
  instead of building strings: its Rocq files differ from the old ones
  by layout only (the same text once blanks are removed).
- One copy (tactics): nanocheck/rocq-terms.elpi (Rocq terms of
  naturals, booleans, lists, positions; premises; the symbols of a
  reified goal, `rsym`, and their tables) is accumulated by nano, nanoi
  and nanoi_kripke; nanocheck/rocq-xform.elpi (the formula `xform` of a
  formula) by nano and nanoi_kripke, each giving its term encoding by
  one clause of `rq-term-sym`.  nanoi-reify.elpi uses them and gives
  `rb-stage` (the stage argument of nanoi and nanoi_kripke).
- One copy (provers): nano/lists.elpi (`fewer-first`, `app-list`),
  accumulated by nano-core.elpi and nanoi-core.elpi.  The code counts of
  nano/README.md (core, lists and front file) are unchanged.
- lemma-test.elpi: signature of `lemma-problem` in Elpi 4 syntax.
- Docs: README.md (the Elpi files of each tactic), nano/README.md (file
  tables, test results with the step budget), FO-CHECK.md (TSk dropped),
  nanobench/README.md (the results of nano before the faithful port and
  the merge of the two translators moved to nanobench/LOG.md).

Lines: MesonFTerm.v 135 → 114, MesonFCheck.v 875 → 849, MesonFICheck.v
892 → 855, MesonNano.v 723 → 621, MesonNanoI.v 218 → 194,
MesonNanoIKripke.v 242 → 177, IPCFmp.v 435 → 430, tofcheck.elpi
868 → 764, toficheck.elpi 646 → 535, nanoi-reify.elpi 178 → 147; new:
fform.elpi 123, rocq-terms.elpi 103, rocq-xform.elpi 35, lists.elpi 17.

## Head-first database copies (25 December, branch nanoi-copyfix)

nanoi's database holds each entry as its head (atom, prefix, position,
ground flag) and its way, both abstracted over the same variables; an
extension candidate copies its way only after the path-limit and prefix
tests (`literal P K H L`, `split`, `fresh`, `inst` in nanoi-core.elpi).
Checks and timings: doc/nanoi.typ, *Head-first copies*. Code counts in
README.md updated (nanoi 431 → 442 lines).
