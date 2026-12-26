# Cleaning of the provers nano, nanoi, nanoi_kripke and meson (25 December 2026)

Branch `prover-clean` (from main 0cc883c0). Goal: make the code of the
provers readable, so that the preprocessor (prep/) can later be a
separate tool with one interface. The behaviour stays the same. prep/*,
MesonPrep.v and MesonFTerm.v are not touched (other branches change
them).

## Problems found

Duplicated code (the three Rocq tactics nano, nanoi, nanoi_kripke):

1. Two copies of the first-order reification of a Rocq goal: `rf`, `rt`,
   `rts`, `in-domain` in MesonNano.v and `rb-rf`, `rb-rterm`, `rb-rts`,
   `rb-in-domain` in nanocheck/nanoi-reify.elpi. They differ only in the
   term of a function symbol (nano: the constructor `fa K Ts`; nanoi: its
   unary encoding, the predicate `fa K Ts T`), in the test of an
   implication (nanoi also checks that the conclusion is a proposition,
   always true there) and in the error messages.
2. Three copies of "a variable of type D in the context or in the
   section": nano's `element` (its first clauses), `rb-element`
   (nanoi-reify.elpi) and `ts-ctx-element` (nanoi-sorts.elpi).
3. Three copies of "A is a proposition": `ni-is-prop` (MesonNanoI.v),
   `rb-is-prop` (nanoi-reify.elpi) and `prep-is-prop` (prep/elpi/mono.elpi, used
   by nano's reifier: the prover depends on a preprocessor helper).
4. The rule `rq-term-sym T K Ts :- unfa T K Ts` (nanoi's terms for
   rocq-xform.elpi) is written twice (MesonNanoIKripke.v,
   nanoi-sorts-rebuild.elpi), and nanoi's `ts-mk-term` is apart from it
   (nanoi-sorts.elpi).
5. nano: `nano-prove` and `nano-prove-sorted` repeat the search, the
   translation of the certificate and the refinement; nanoi_kripke: the
   two clauses of `kr-solve` repeat the search, the translation and the
   reification of the formula.
6. nano's `solve` rewrites `ts-element-or-unit` (prep/elpi/types.elpi) by hand
   (an element of a sort, else the sort `unit` added).

Unclear interfaces:

7. The calls to the preprocessor are spread over each tactic: nano's
   `solve` calls prep-mono-facts, ts-domains-of, ts-domain-clauses,
   ts-sorted-element; its reifier calls ts-guard-all, ts-guard-ex;
   nano-prove-sorted calls ten ts-* predicates. There is no place that
   says "here the prover calls the preprocessor".
8. MesonNanoIKripke.v imports MesonNano.v (the tactic nano and its
   Elpi program) though it only needs MesonFCheck.v and MesonPrep.v.

Not changed (listed for later):

- nanocheck/tofcheck.elpi (nano, fcheck) and nano/toficheck.elpi (nanoi,
  ficheck) have about 20 predicates of the same names with similar code
  (the memo of ground terms `gmemo`, `gterm-m`, the object table, `isw`,
  `collect`), but over different types (`gt` and `gterm`, `oent` and
  `okey`) for different checkers; sharing them needs a common term type
  in fform.elpi, a larger change of the two translators.

## Fixes

(One commit each; see `git log`.)
- Problems 2, 3: `rq-ctx-element` and `rq-is-prop` in
  nanocheck/rocq-terms.elpi, used by the three tactics.
  Since prep-tool M5, the element finders are one, `prep-element` and
  `prep-ctx-element` (prep/elpi/types.elpi): `rq-ctx-element`, nano's
  `element` and `ts-sort-element` are gone.
- Problems 1, 4: one reification `rq-rf`, `rq-rt` in
  nanocheck/rocq-terms.elpi; each tactic gives its terms (`rq-mk-term`,
  `rq-term-sym`, once for nanoi and nanoi_kripke in nanoi-reify.elpi) and
  the prefix of its errors (`rq-who`). Changes, on goals that are not
  propositions or not first order only: nanoi_kripke's errors start with
  "nanoi_kripke:" (was "nanoi:"), nanoi's quantifier error says "(not a
  sort)" (was "(one domain only)", wrong since nanoi reads several sorts).
- Problems 5, 6, 7 for nano (MesonNano.v): `nano-search` (search,
  translation of the certificate) shared by `nano-prove` and
  `nano-prove-sorted`; one section "the preprocessor" with the only calls
  into prep/ (`nano-prep`: the facts and the sorts; `nano-prove-sorted`,
  which takes its element by `ts-element-or-unit`).
- Problems 5, 7 for nanoi_kripke (MesonNanoIKripke.v): `kr-search`
  shared by `kr-prove` (one type) and `kr-prove-sorted` (several types,
  in a section "the preprocessor"); `solve` chooses between them.
- Problem 8: MesonNanoIKripke.v imports MesonPrep.v instead of
  MesonNano.v.
- README.md: "Where the provers call it", in the section on the
  preprocessor.

## Left for the separation of the preprocessor

The provers still use a few helpers of prep/ for their own code; when
prep/ becomes a tool of its own, these move to rocq-terms.elpi (prep/
can then use them from there):
- `prep-sort?` (prep/elpi/mono.elpi): nano's `solve` introduces the
  variables over a sort first;
- `ts-beta` and `ts-hd-types` (prep/elpi/types.elpi): nano's equality axioms
  (`ts-beta`; `hd-types` in MesonNano.v is a copy of `ts-hd-types`);
- `ts-constant-constructor` (prep/elpi/types.elpi): `prep-element`;
- `ts-domain-clauses` (prep/elpi/types.elpi): the clauses `rq-domain D`.

Similar but not shared: the equality axioms of meson (MesonFO.v: one
polymorphic reflexivity and transitivity, the congruences of every
symbol) and of nano (MesonNano.v: for each sort, over the symbols of the
reified goal); sharing them would change the facts given to nano.

## Simplified design (proposal, 25 December)

What a reader must learn today for nano, nanoi, nanoi_kripke, and what
the proposal keeps. "Done" items keep the behaviour and are made on this
branch; "for the user" items change behaviour (proof terms, the formula
given to a search, or a theorem statement) and are only proposed.

| Piece | Today | Proposed |
|---|---|---|
| Reification of a first-order goal | two copies (nano, nanoi) | one, `rq-rf` (done) |
| Calls into prep/ | spread over each tactic | one marked place per tactic (done) |
| Search + translation of a certificate | written twice in nano and in nanoi_kripke | `nano-search`, `kr-search` (done) |
| Routes per tactic | nano: one sort / sorts; nanoi: propositional / one sort / sorts; nanoi_kripke: one sort / sorts | for the user: see 1, 2 below |
| Readings of `xform` for the checkers | `nanof` (⊤, ⊥ as atoms kt, kf) and `fixf` | for the user: see 3 |
| Choice "one sort or sorts" | nano: an element in the context, a constant or a constructor; nanoi, nanoi_kripke: an element in the context | for the user: see 4 |
| Symbol numbering | the translators number symbols by name ("p:K", "f:K"), the tables map names back to the reifier's numbers | for the user: see 5 |

For the user (each removes a concept, each changes behaviour):

1. **One route for sorts.** The one-sort route is the sorted route with
   one sort: nano would always call `nano-prove-sorted` (a sort with an
   element known has no guard there), nanoi_kripke always
   `kr-prove-sorted`. Removes `nano-prove`, `kr-prove` and the choice
   between routes. Changes: the domain becomes `{i & S i}` for every goal,
   the proof terms change, nanoi's guards are added on one-sort goals
   (nanoi keeps all guards: its search gets harder; to be measured on the
   153 ILTP problems before deciding).
2. **nanoi without its propositional route.** Propositional goals would
   go through the first-order route (rebuilt proof term), over `unit` as
   nanoi_kripke does. Removes from nanoi `ni-rf`, `ni-icert`, `ni-env`,
   `nanoi_propp_sound` and the use of nano/toicheck.elpi (925 lines) and
   IPCFmp.v (they stay for imeson_conn). Changes: the proof terms of
   propositional goals; the rocqi.sh benchmark (21 problems) measures this
   route and would go.
3. **One reading of `xform`.** `nanof` codes ⊤ and ⊥ by two atoms because
   nano has no ⊤, ⊥; `fixf` keeps them. One reading would need nano to
   read ⊤, ⊥ (a change of nano's input) or ficheck to accept the atoms
   (a change of `nanoik_sound`'s statement).
4. **One rule "one sort or sorts"** for the three tactics (nano's, the
   more permissive). Changes which goals nanoi and nanoi_kripke read with
   guards.
5. **Symbols numbered once.** If the translators (tofcheck, toficheck)
   numbered the symbols as the reifier does, the name tables (`rq-table`'s
   names, `rq-sym-index`, `kindex`, `collect`) would go. Changes the
   certificates (the numbers of the symbols), and the drivers outside
   Rocq (nanocheck/test.elpi, nanobench) that use the names.

## Checks of the cleaning (commits up to 99200a6a)

After each step: `make` (incremental), the outputs of the 17 files
tests/*.v (Print Assumptions included), nano/test.sh, nano/testi.sh and
nanocheck/test.sh identical to main 0cc883c0 (times removed). At the end
(25 December, one run each, 4 GB, load 2 to 8, not pinned): rocqi.sh
21/21 closed; rocqfo.sh 153/153 closed with `nanoi` (median 1.1 s, at
most 23 s); 153/153 with `nanoi_kripke`, `classic` alone (median 1.6 s,
at most 36 s). Loading (`From Meson Require Import X`, taskset -c 4, 5
runs, medians, main / this branch): MesonNano 0.92 s 268 MB / 0.92 s 268
MB; MesonNanoI 0.89 s 251 MB / 0.91 s 251 MB; MesonNanoIKripke 0.95 s
274 MB / 0.93 s 268 MB (it no longer loads nano).

## The simplifications 1-5 (approved 25 December)

Done in the order 3, 2, 1 (4 is part of 1: with one route there is no
choice to make; 5: see the end). Decisions of 26 December: item 2
reverted (it loses 5 of the 21 propositional problems, measures below);
item 1 reverted for nano (25 % slower on ILTP, TRIED.md) and nanoi
(it loses the first-order ILTP problems), not done for nanoi_kripke; item 5 postponed
to the separation of prep/.

- 3, one reading of `xform`: `xread qt qb` (MesonXRead.v, new) reads ⊤
  and ⊥ as the given formulas; `nanof kt kf` and `fixf` are now
  definitions by `xread` (nano: the two atoms, nanoi: `QTop`, `QBot`),
  and one lemma `xread_holds` replaces the two inductions. The statements
  of `nanof_sound`, `nanoik_sound` and the certificates are unchanged;
  checks identical to main.
- 2, nanoi without its propositional route: every goal goes through the
  first-order route (the proof term rebuilt from the certificate), a goal
  without quantifier over `unit` (`rb-domain`, nanocheck/nanoi-reify.elpi,
  now shared with nanoi_kripke). Removed from MesonNanoI.v: the
  propositional reification and certificate terms (`ni-rf`, `ni-icert`,
  `ni-env`, ...), `nanoi_propp_sound` and the imports of MesonCore,
  MesonLJ, MesonIConn, IPCFmp; nano/toicheck.elpi is no longer in the
  tactic (it stays for nanobench/rocqi.sh, which now proves its lemmas
  with `icheckp_fsem`, IPCFmp.v). tests/*.v: same outputs (the
  propositional goals of tests/NanoI.v proved, `Print Assumptions`
  closed). Measures: below. **Reverted** (26 December, user decision):
  nanoi keeps its propositional route (`ni-rf`, `nanoi_propp_sound`,
  toicheck); only `rb-domain` (shared with nanoi_kripke) stays.
- 1 (and 4), nano (**reverted** 26 December, 25 % slower, TRIED.md): one route, the reading in the sum of the sorts, for
  every goal (one sort with an element known included: it has no guard,
  its symbols read their arguments through `cast`). Removed from
  MesonNano.v: `element`, `nano-prove` and the choice in `solve`.
  tests/*.v: same outputs.
- 1 (and 4), nanoi (**reverted** 26 December, see the measures): one route for the first-order goals, the reading in
  the sum of the types (`ts-nanoi-fo`), one type included (propositional
  goals: icheckp, as on main); the elements of the types known in the
  context become constants of the guarded formula, with their typing
  axioms (without them `∃x, p x ∧ q x` from `∀x, p x → q x` and `x0 : T`
  is not found: tests/NanoIFO.v). This also applies to nanoi_kripke's
  sorted route. `ts-reify` computes the types itself. tests/*.v: same
  outputs. Measures: below.
- 1, nanoi_kripke: **not done**. With one route (`kr-prove-sorted` for
  every goal), the test `shared` of tests/NanoIKripke.v (one type, the
  certificate has terms exponential as trees) is not proved in 900 s
  (0.1 s with the one-type route); the build fails. The choice stays in
  MesonNanoIKripke.v (`kr-sorted-goal`, moved from nanoi-sorts.elpi).
  Kept so (user decision, 26 December).
- 5, symbols numbered once: **postponed** (user decision, 26 December)
  to the separation of the preprocessor. prep/elpi/types.elpi (not edited
  on this branch: owned by the preprocessor work) takes the lists of
  names "p:K", "f:K" of the translators and reads the symbols back with
  `rq-sym-named` (`ts-xrs`, `ts-arg-sorts`, `ts-out-sorts`, the tables
  of the sorted routes). Numbering the symbols once needs these
  predicates to take the reifier's numbers instead: a change of the
  interface of prep/elpi/types.elpi, to be made with the preprocessor.

## Measures of items 2 and 1 (25 December)

nanobench/rocqfo.sh with the tactic, TLIM=300 s, 4 GB, pinned on one
E-core (taskset -c 4 before, 5 after), one run per problem; ILTP:
the 21 propositional problems of rocqi and the 153 first-order ones of
nanobench/results/nanoi-fo-sample.txt. Times are wall-clock seconds;
medians on the problems proved by both.

Item 2 (before: 68e81f64, after: afa502a4):

| Set | proved before | proved after | lost / gained | median before / after |
|---|---|---|---|---|
| nanoi, 21 propositional | 21 | **16** | **5 / 0** (McNemar exact p = 0.0625) | 1.71 / 0.88 s |
| nanoi, 153 first-order | 153 | 153 | 0 / 0 | 1.35 / 0.94 s |
| nanoi_kripke, 153 | 153 | 153 | 0 / 0 | 1.73 / 1.71 s |

**Slowdown of item 2**: the propositional problems SYJ205+1.012, .013,
.014, .020 (2.6 to 4.1 s before) are not proved in 300 s; SYJ202+1.005
(59 s before) fails after 135 s at 3.3 GB; SYJ202+1.004 goes from 7 s to
32 s. The rebuild of a proof term is much slower than the reflective
check `icheckp` on these. Reverted on 26 December (the user decided).


Item 1 for nanoi (2127b487, with item 2 reverted: ad3dd1ed), same
protocol, core 5: the 21 propositional problems 21/21 (median 1.97 s
before, 1.86 s after; they do not take this route). The 153 first-order
problems: **the first 7 are all lost** (AGT002+2, AGT004+2, AGT015+1,
AGT017+1, ALG200+1: 5.6 to 17 s before, now stopped at the 3.6 GB
memory limit after 110 to 125 s; ALG201+1 and GEJ001+2: 5.2 s and 1.5 s
before, now not finished in 300 s). The run was stopped there (the rest
would take over 5 h). McNemar on these 7: 7 to 0, exact p = 0.016. The
guarded reading of nanoi (every quantifier guarded, a typing axiom per
function symbol) makes the search much harder on one-type goals. Reverted on
26 December by 9b3b695e (the user decided); the record is in TRIED.md.

Loading (26 December, ad3dd1ed, `From Meson Require Import X`, taskset
-c 4, 5 runs, medians, load up to 9, main 0cc883c0 / this branch):
MesonNano 0.96 s 268 MB / 0.95 s 268 MB; MesonNanoI 0.97 s 251 MB /
0.95 s 251 MB; MesonNanoIKripke 0.99 s 274 MB / 0.97 s 268 MB.
`Print Assumptions` of tests/*.v: identical to main (no new axiom).

Item 2, second try (0e3ae87a): one reification for nanoi's
propositional and first-order goals (`rq-rf`); `ni-rf`, `patom` and its
table removed (43 lines); propositional certificates still checked by
`icheckp`. Nothing lost, same times (21 + 153 problems, alternated runs:
TRIED.md).

# meson (branch meson-clean2, 26 December 2026)

The same method for the tactics meson, `meson [..]`, rw_meson, imeson,
imeson_conn and their checkers (Meson.v, MesonFO.v, MesonCore.v,
MesonClassic.v, MesonReify.v, MesonDec.v, MesonNC.v, IMeson.v,
IMesonConn.v, MesonIConn.v, MesonLJ.v). The behaviour stays the same.
Not touched: the call of the preprocessor (tag `mono`, prep/elpi/mono.elpi in
MesonFO.v) and the 5 ms clock test of `unify-atom` (both are changed by
the branch meson-prep).

## Problems found

Duplicated code:

1. The formula read back from `flat false f` (`fm`, `read-fm`) is
   written twice: IMeson.v and IMesonConn.v.
2. The decidable atoms of a goal (their codes, as a Rocq list, and the
   witness of `all_dec`): the same 7 lines in the `solve-goal` of
   IMeson.v and of IMesonConn.v.
3. "The hypotheses in Prop as premises of the goal" is written in
   `reify-goal` (MesonReify.v) and again in Meson.v's `solve-goal`; the
   Rocq lists of the atoms in `reify-goal` and in Meson.v's
   `sound-theorem`.
4. The failure message of a search (time limit, budget, no proof) is
   written three times (`search-failed`, `imeson-failed`,
   `imeson-conn-failed`), and so is the run of a search under the budget
   of the tags (`budget-init L, if (budget-limit L ==> P) true
   (budget-limit L ==> Failed)`).
5. The Ltac closers `meson_close`, `imeson_close` and
   `imeson_conn_close` are the same tactic.
6. `sk-args` (MesonFO.v) is `head-args` (MesonReify.v); `member`
   (IMesonConn.v) is `std.mem`.

Unclear interfaces:

7. MesonReify.v (the database `meson.db` shared by the five tactics)
   does not say what it offers; a reader has to search the tactics to
   know which predicates are the interface.
8. The settings of a call are a record of six positional fields
   (`settings U V C E B Z`) read by six accessors, while the time limit
   is a fact assumed apart (`deadline`): two styles for one thing, and
   each tag rewrites the whole record. Done after the merge of
   meson-prep (proposal 1 below).

Not shared with nano* (and why):

- `is-prop`, `nat`, `rocq-seq` of meson.db are `rq-is-prop`, `rq-nat`,
  `rq-list` of nanocheck/rocq-terms.elpi, but rocq-terms.elpi needs the
  formula types of nano (`form`, `ind`, nano/fform.elpi): meson would
  load them for three one-line helpers.
- The equality axioms (see the end of the nano part above).

Routes kept although no tactic needs them: the profile of the searches
(`MESON_PROFILE`, MesonFO.v) and `meson_split` (Meson.v) are used by
bench/run.sh and bench/BOOSTFIX.md.

## Current and proposed design

| Piece | Today | Proposed |
|---|---|---|
| Goal with its hypotheses, atoms as Rocq lists | written in reify-goal and in Meson.v | one predicate each in meson.db (done) |
| Decidable atoms of a goal | twice (imeson, imeson_conn) | one predicate in meson.db (done) |
| Formula read back from `flat` | twice | in meson.db (done) |
| A search under the budget, its failure message | three times | `with-budget`, `search-failed Who` in meson.db (done) |
| Closing tactic | three copies | `meson_close` in MesonReify.v (done) |
| Settings of the tags | a record + a fact | facts only, one per tag (done, after meson-prep) |

## Fixes

(One commit each; see `git log`.)
- Problem 3: `goal-premises` and `atom-lists` in meson.db, used by
  `reify-goal` and by meson's `solve-goal` and `sound-theorem`.
- Problem 2: `decidable-atoms` in meson.db, used by imeson and
  imeson_conn.
- Problem 1: `fm`, `read-fm` in meson.db. Their constants `tt`, `ff`
  are now `top`, `bot`: `tt`, `ff` in meson.db overload the booleans and
  Elpi's type checker rejects `M = tt` in MesonFO.v.
- Problem 4: `with-budget P Fail` and `search-failed Who NoProof` in
  meson.db; meson, imeson and imeson_conn give only their name and their
  "no proof" message. The messages are the same strings as before.
- Problem 5: one `meson_close`, in MesonReify.v.
- Problem 6: `head-args` and `std.mem` instead of their copies.
- Problem 7: each file starts with its interface (MesonReify.v: the
  main predicates of meson.db by use); one sentence for each lemma that
  had none (MesonNC.v, MesonIConn.v, MesonLJ.v).

Before / after, the end of imeson's `solve-goal` (IMeson.v):

    dec-atoms 0 Ps PKs PWs,
    dec-atoms 1 {std.map Bs (b\ t\ t = {{ is_true lp:b }})} BKs BWs,
    std.append PKs BKs Ks, std.append PWs BWs Ws, all-dec Ws W,
    std.map Ks nat KTs, rocq-seq {{ nat }} KTs DsT,
    ...
    budget-init L,
    if (budget-limit L ==> prove [] (st [] [] [] Ds) N G0 0 1 Pf) true
       (budget-limit L ==> imeson-failed),

plus the 7 lines of `imeson-failed`, became

    decidable-atoms Ps Bs Ks DsT W,
    ...
    with-budget (prove [] (st [] [] [] Ds) N G0 0 1 Pf)
      (search-failed "imeson" (coq.ltac.fail _ "imeson: no intuitionistic proof found")),

No route, special case or option was removed.

## For the user (not done)

1. **Settings as facts** (problem 8), **done** after the merge of
   meson-prep: each tag adds one fact (`budget B`, `no-views`,
   `size-limit Z`, `unfolding U`, `deadline D`, `prep-mode M`, ...)
   assumed by `with-tags`; a fact not assumed has its default as the
   last clause. One reader `read-tags` (MesonReify.v) for all the tags,
   the record `settings` (read by position in six places) and the second reader of
   `time`, `prep`, `early` (`fact-tags`) are gone. The list of tag names
   of `unfold-names` is kept (it ends the constants after `unfold`).
2. **The Tactic Notations** of meson, `meson [..]`, imeson,
   imeson_conn are written for 0, 1 and 2 integer tags each (12
   notations): `ident_list` cannot hold an integer. A single string
   argument for the tags would remove 8 of them, but changes the syntax
   of the tags (`meson "budget 100"`).
3. Kept, although no tactic needs them: the profile of the searches
   (`MESON_PROFILE`, `profile-tries`, MesonFO.v) and `meson_split`
   (Meson.v), used by bench/run.sh and bench/BOOSTFIX.md. Removing them
   changes no search but removes bench tools.

## Checks of the meson cleaning (commits up to the last of meson-clean2)

After each step: incremental `make` (with bench/*.v), the outputs of the
17 files tests/*.v, `Print Assumptions` and the statements of the main
theorems (meson_dec, meson_sound, imeson_sound, iconn_sound, nmeson_dec,
nmeson_sound_dec, icheck_sound, the lemmas of MesonFO.v) and the failure
messages of meson, `meson [..]`, imeson, imeson_conn (no proof, budget,
time, unknown tag) identical to the base 580acda4. No benchmark and no
timing (user decision, 26 December).

Decisions of 26 December on these proposals: 1, settings as facts: yes,
after the branch meson-prep is merged (done). 2, one string for
the tags: no, the 12 notations stay. 3, the bench tools
(`MESON_PROFILE`, `meson_split`) stay.
