# Can meson close the steps inside long mathcomp proofs?

The scan of whole lemmas (bench/boot/BOOT-COVERAGE.md) found no solved
lemma whose original proof has 4 lines or more.  This experiment asks the
same question one level down: inside the long proofs of mathcomp boot,
which of the intermediate goals does meson close, and how many original
sentences would one meson call replace?

Measured on 2026-12-22/23, branch meson-steps (meson-bootscan 23da955 +
meson-boostfix 2bcd3f2: unfolding of atoms to connectives, views,
no anomaly from open atoms), Rocq 9.1.1, rocq-elpi 3.4.0, mathcomp 2.5.0,
native switch, laptop shared with other jobs.

## Corpus

The proofs of mathcomp boot (20 modules) and of Corelib's `ssrbool` and
`ssrfun` with at least 3 lines holding a tactic sentence (4 lines or more
counting the line of `Qed`): 517 proofs (the ~519 of the plan).  With
4 tactic lines or more there would be 304.  `Proof.`, bullets and braces
are not tactic sentences.

## Method

- **Replay.**  Each source file is copied (`bench/steps/work/S_<mod>.v`,
  meson imported first, the module's own qualified names renamed to the
  copy) and replayed by `fcc` with coq-lsp's `goaldump` plugin, which
  gives, for every sentence, its position and the goals after it
  (focused goals and the stack of bullets and braces).  The copies compile
  as the originals, except the Corelib `ssrbool` copy which stops at line
  1453 (a clash with the loaded original), after its 2 long proofs, and
  the Corelib `ssrfun` copy, which has no long proof.
- **Goals tried.**  Before every tactic sentence `i` of a long proof, the
  first goal (the one that `i` works on: mathcomp's default goal selector
  is 1).  One goal per tactic sentence.
- **Branch.**  With `T(k)` the number of open goals after sentence `k`,
  the branch of `i` ends at the first `j >= i` with `T(j) = T(i-1) - 1`:
  the goal and every goal it spawned are closed.  The tactic sentences
  `i .. j` are what one meson call would replace.
- **Attempts** (`timeout 5`, default tags, each inside `Fail (cut True;
  [..|]; fail)` so that the replay goes on with the original script):
  `meson`, `meson []`, and `meson [facts of the branch]`, the facts being
  the identifiers of the sentences `i .. j` that name a lemma or a view of
  mathcomp boot or Corelib (`bench/steps/Classify.v`, the same test as
  `bench/boot/BootCov.v`).  Local hypotheses are in the context, meson
  uses them anyway.
- **Saved sentences.**  In each proof, the closed goals whose branch is
  not inside the branch of another closed goal; each saves the sentences
  of its branch but one.
- Runs: `sh bench/steps/run.sh prep|run|rerun|why ..` (header of
  `run.sh`), `ocaml bench/steps/steps.ml` (generator), `ocaml
  bench/steps/report.ml MODS` (tables); every Rocq run under nice -n 19,
  `ulimit -v` 8 GB then 4 GB (after the session crash), a wall-clock limit
  and a watchdog (no output for 600 s ends the run: an attempt that its
  `timeout 5` did not stop, `HANG` in the log; the goals left are run
  again).  Results: `bench/steps/probes_<mod>.txt` (one line per goal: id,
  lemma, branch size, facts, goal, original script), `bench/steps/log/`.

## Results (18 modules; prime in progress)

Status 2026-12-23 10:45: every module but `prime` is run; 330 goals of
`seq` (218), `fintype` (95) and `bigop` (17) are still to run (their runs
were cut by attempts that `timeout 5` did not stop, see below), and 147
goals whose timeouts had less than 4.5 s of CPU (machine loaded) are run
again (`bench/steps/redo.txt`).  Of the 2116 timeouts so far, 2069 had at
least 4 s of CPU: the load did not change them.

"closed": by at least one of the three attempts; "alone": by `meson` or
`meson []`; "sentences saved": see Method.  One goal is tried per tactic
sentence, so "goals tried" is also the number of tactic sentences of the
long proofs.

| module | long proofs | goals tried | run | closed | closed alone | closed, branch >= 2 sentences | sentences saved | proofs in 1 call |
|---|---|---|---|---|---|---|---|---|
| Corelib ssrbool | 2 | 9 | 9 | 0 | 0 | 0 | 0 | 0 |
| eqtype | 3 | 15 | 15 | 0 | 0 | 0 | 0 | 0 |
| ssrnat | 22 | 87 | 87 | 8 | 0 | 1 | 2 | 1 |
| seq | 106 | 542 | 324 | 12 | 3 | 0 | 0 | 0 |
| choice | 9 | 68 | 68 | 0 | 0 | 0 | 0 | 0 |
| path | 55 | 272 | 272 | 10 | 3 | 0 | 0 | 0 |
| div | 29 | 157 | 157 | 9 | 0 | 0 | 0 | 0 |
| fintype | 42 | 184 | 89 | 7 | 0 | 0 | 0 | 0 |
| fingraph | 31 | 199 | 199 | 14 | 0 | 0 | 0 | 0 |
| tuple | 6 | 30 | 30 | 1 | 0 | 0 | 0 | 0 |
| finfun | 5 | 50 | 50 | 1 | 0 | 0 | 0 | 0 |
| bigop | 44 | 231 | 214 | 11 | 2 | 0 | 0 | 0 |
| monoid | 2 | 6 | 6 | 0 | 0 | 0 | 0 | 0 |
| nmodule | 2 | 7 | 7 | 0 | 0 | 0 | 0 | 0 |
| finset | 64 | 300 | 300 | 25 | 2 | 0 | 0 | 0 |
| binomial | 18 | 269 | 269 | 6 | 0 | 0 | 0 | 0 |
| generic_quotient | 3 | 16 | 16 | 2 | 0 | 0 | 0 | 0 |
| ssrAC | 3 | 15 | 15 | 1 | 0 | 0 | 0 | 0 |
| prime | 70 | 589 | (running) | | | | | |
| total without prime | 446 | 2457 | 2127 | 107 (5.0 %) | 10 | 1 | 2 | 1 |

(Corelib `ssrfun` and mathcomp's `ssrbool`, `ssrfun` have no long proof.)

- **107 of 2127 goals are closed, and 106 of them are goals whose branch
  is a single sentence**: one meson call replaces one tactic, nothing is
  saved.  By branch size: 106 closed of 736 one-sentence goals (14 %), 1
  of 1391 goals with a branch of 2 sentences or more.
- **One proof becomes one meson call**: `ssrnat.leq_mul` (3 sentences:
  `move=> le_mn1 le_mn2; apply (@leq_trans (m1 * n2)). by rewrite leq_mul2l
  le_mn2 orbT. by rewrite leq_mul2r le_mn1 orbT.`) is `meson [leq_trans;
  leq_mul2l; orbT; leq_mul2r]` (0.32 s).  It is a 3-line proof: none of the
  304 proofs with 4 tactic lines or more is closed as a whole, as in the
  whole-lemma scan.
- **Lines that could be saved: 2** (out of 2457 sentences).
- The closing attempt is almost always the one with the facts of the
  branch: 97 goals only with them, 5 also alone, 4 alone only; propositional
  `meson`: 1.  Time of the successes: median 0.2 s, max 4.7 s.
- Which one-sentence steps meson replaces (original tactic, closed /
  tried): `by rewrite` 42 / 344, `by apply:` 12 / 75, `by exists` 10 / 36,
  `by move=>` 9 / 45, `exact:` 6 / 9, `by case:` 5 / 54.  These are
  one-tactic steps whose rewriting lemmas meson can use as first-order
  facts once given (`by rewrite !mem_index_iota => /andP[..]`,
  `by apply/bigcupsP=> i /dUF; rewrite disjoint_sym disjoint_subset`).

### Why the closed goals are one-tactic steps

A goal with a branch of 2 sentences or more is a goal that the author
split: by `have`, a case analysis, an induction, or a chain of rewrites
that transform the goal step by step.  Each of these needs what meson does
not do: induction (`elim`), case analysis on a data type (`case: n`),
rewriting under binders and inside terms (`rewrite` of arithmetic or of
big operators: `big_mkcond`, `addnBA`), computation (`/=`), or an
intermediate formula that does not occur in the goal (`have`,
`apply (@leq_trans (m1 * n2))`: in `leq_mul` meson finds the witness
`m1 * n2` itself, which is why this one works).  Once the author has done
the split, what is left at the leaves is often a first-order consequence
of 1 to 4 lemmas, and that is what meson closes (14 % of them).

The first tactic of the 1391 goals with a branch of 2 sentences or more
(not closed but one): `rewrite` 404, `have` 179, `move=>` 170, `case` 113,
`elim` 92, `apply` 87, `pose` 48, `exists` 25, `set` 18, `suff(ices)` 28.

### Examples (all the closed goals: `EX` lines of `ocaml bench/steps/report.ml`)

The only branch of several sentences, then the closed one-sentence goals
with the longest original sentence.

| goal (context shortened) | original | meson |
|---|---|---|
| `ssrnat.leq_mul`: `m1 <= n1 -> m2 <= n2 -> m1 * m2 <= n1 * n2` | 3 sentences (above) | `meson [leq_trans; leq_mul2l; orbT; leq_mul2r]` 0.32 s |
| `path.homo_sort_map`: `leT' (f (nth x s y)) (f (nth x s z)) \|\| leT' (f (nth x s z)) (f (nth x s y))` with `leT_total`, `f_homo` | `by case/orP: (leT_total (nth x s y) (nth x s z)) => /f_homo ->; rewrite ?orbT.` | `meson []` 0.09 s |
| `path.filter_sort`: `leT (nth x s y) (nth x s x) ==> (x < y) -> leT (nth x s z) (nth x s y) ==> (y < z) -> x < z` with `leT_tr`, 3 hypotheses | `by rewrite (leT_tr _ _ _ yz zx) (leT_tr _ _ _ zx xy); apply: ltn_trans.` | `meson [ltn_trans]` 0.27 s |
| `bigop.big_enumP`: `perm_eq e (enum cP)` with `uniq e`, `forall i, (i \in e) = P i` | `by apply/uniq_perm=> // [\|i]; rewrite ?enum_uniq ?mem_enum ?mem_e.` | `meson [uniq_perm; enum_uniq; mem_enum]` 1.64 s |
| `fingraph.dfs_pathP`: `true && [disjoint x1 :: p1 & v]` from `[disjoint x :: p & v]`, `x1 :: p1 \subset p` | `by move: not_pv; rewrite disjoint_cons => /andP[_ /disjointWl->].` | `meson [disjoint_cons; andP; disjointWl]` 3.79 s |
| `bigop.exchange_big_dep_nat_idem`: `(i \in index_iota m1 n1) && P i -> (j \in index_iota m2 n2) && Q i j -> xQ j` | `by rewrite !mem_index_iota => /andP[mn_i Pi] /andP[mn_j /PQxQ->].` | `meson [mem_index_iota; andP]` 0.28 s |
| `finset.imset_disjoint`: `(exists x, (x \in A) && (x \in B)) -> exists x, (x \in f @: A) && (x \in f @: B)` | `by move=> [x /andP[xA xB]]; exists (f x); rewrite !mem_imset ?xA.` | `meson [andP; mem_imset]` 0.25 s |
| `finset.bigcup_disjointP`: `\bigcup_(i \| P i) F i \subset [predC U]` from `forall i, P i -> [disjoint U & F i]` | `by apply/bigcupsP=> i /dUF; rewrite disjoint_sym disjoint_subset.` | `meson [bigcupsP; disjoint_sym; disjoint_subset]` 1.35 s |
| `div.ltn_divLR`: `0 < d -> m %/ d < n -> m < n * d` | `by rewrite -(leq_pmul2r d_gt0); apply: leq_trans (ltn_ceil _ _).` | `meson [leq_pmul2r; leq_trans; ltn_ceil]` 0.20 s |
| `div.gcdnAC`: `(gcdn (gcdn m n) p %\| m) && true && (gcdn (gcdn m n) p %\| n)` | `by rewrite !(dvdn_trans (dvdn_gcdl _ p)) ?dvdn_gcdl ?dvdn_gcdr.` | `meson [dvdn_trans; dvdn_gcdl; dvdn_gcdr]` 0.16 s |

### Attempts that `timeout 5` does not stop

Eight attempts ran far past their 5 s timeout, with the CPU busy (not a
loaded machine): 5 ended (`bigop.telescope_sumn_in` 1357 s,
`fingraph.intro_adjunction` 1132 s, `div.modnB` 348 s, `div.coprimeMr`
124 s, `div.coprimeP` 89 s) and 3 never did (killed after 600 s without
output: `fintype.card_le1_eqP` `meson []`, `seq.rotD` and
`seq.perm_allpairs_dep` with the facts).  Example:
`fintype.card_le1_eqP`, goal `y = x` with `Ale1 : {in A, forall x0, A =i
pred1 x0}`, `xA : x \in A`, `yA : y \in A`: `meson []` does not return.
`Timeout` can only interrupt meson where Rocq checks for it; these runs
spend their time where it does not (not located yet; a candidate is
Rocq's unification, whose catch-all handlers in `pretyping/evarconv.ml` turn
a `Timeout` into a unification failure).  This is a
bug for the meson fixes: a bench or a user script can hang.

## What the closed steps replace

Of the 107 closed goals (prime not counted), 106 have a branch of one
sentence: meson replaces a one-liner, never a rewrite chain or a case
split spread over several sentences.  The one-liners it replaces:

| original one-liner | closed / tried | typical shape |
|---|---|---|
| `by rewrite ..` | 42 / 344 | rewrites with lemmas that are first-order facts once given: `by rewrite !mem_index_iota => /andP[..] ..` |
| `by apply: ..` (views, `apply/..`) | 12 / 75 | a lemma or view applied, side conditions from hypotheses |
| `by exists ..` | 10 / 36 | the witness is a subterm of the goal or of a hypothesis |
| `by move=> ..` | 9 / 45 | intro patterns with views (`/andP`, `/f_homo`) |
| `exact: ..` | 6 / 9 | |
| `by case: ..` | 5 / 54 | case on a boolean or a view, not on a data type |

Multi-sentence branches closed: only `ssrnat.leq_mul` (3 sentences, the
whole proof, `apply (@leq_trans (m1 * n2))` and two `by rewrite`; meson
finds the intermediate term `m1 * n2` by unification).  No rewrite chain
and no case split of two sentences or more is closed.

## Why meson fails on the inner goals (sample of 50)

The first 50 goals of `bench/steps/why_sample.txt` (every 20th failed goal
of the 18 modules, not prime), classified by hand from the goal and the
original branch (`probes_<mod>.txt`); the class is the first obstacle.

| cause | goals | examples (goal id: what the original does) |
|---|---|---|
| rewriting with equations inside terms (big operators, `%%`, `\in`, boolean equations) | 19 | `bigop.big_nat_rev.901`: `rewrite (big_addn _ _ 0) big_mkord; rewrite (reindex_inj rev_ord_inj)`; `div.eqn_modDl.287`: `by rewrite -modnDmr eq_mn modnDmr`; `binomial.card_uniq_tuples.334`: `by rewrite all_predI all_predC has_pred1 andbC` |
| case analysis on a data type, an `if`, or a spec (`unliftP`, `insubP`, `eqP` in an `if`) | 8 | `bigop.bigD1_ord.879`: `case: unliftP => [k ->|->]`; `finfun.pfamilyP.205`: `case: ifPn` |
| too big: a branch of 6 to 59 sentences mixing all the rest | 8 | `binomial.Wilson.41` (59 sentences), `choice.tagged_hasChoice.221` (13) |
| higher order: equality of functions or predicates, extensionality, `congr1` of a function | 4 | `bigop.logn_fact.26`: `exchange_big_nat; apply: eq_bigr`; `finset.cover_imset.1807`: `apply/setP=> x` |
| a witness or an intermediate fact that is not in the goal | 3 | `binomial.cards_draws.367`: `exists enum_val`; `finset.can_imset_pre.1501`: `suffices fx: x \in codom f` |
| arithmetic (linear arithmetic, division) | 3 | `div.edivn_eq.21`, `div.coprime_egcdn.999` |
| induction | 3 | `binomial.Vandermonde.276`: `elim: k i`; `finset.fixsetK.2221` |
| computation (`/=`, `unlock`, recursive functions) | 1 | `div.egcdnP.698`: `case: (b) => //=; rewrite natTrecE` |
| not a proposition (`{A : sT \| ..}`) | 1 | `finset.minset_exists.2150` |

Rewriting is the first cause (19 of 50), and it is also inside most of
the "too big" branches.

**Candidates for `rw_meson` (rewriting with the given equations, then
meson, branch meson-boostfix) or `metis` (paramodulation)**: the goals
where the rewriting is first order, at the top of `is_true` atoms or of
equations, with equations given in the branch: `binomial.card_uniq_tuples.334`
(`all_predI`, `all_predC`, `has_pred1`, `andbC`), `div.eqn_modDl.287`
(`modnDmr` and the hypothesis `eq_mn`), `eqtype.total_homo_mono_in.709`
(the hypotheses `aRE`, `rR'E`, boolean equations), `fingraph.dfs_pathP.58`
(`disjoint_cons` and the hypothesis `def_x1`), `finset.bigcup_disjointP.1590`
(`disjoint_sym`, `disjoint_subset`: its sub-goal is closed by meson, the
goal needs one rewrite first), `binomial.cards_draws.388` (`ffunE`,
`imset_f`).  6 of 50.  The rewrites under the binders of big operators
(`big_mkord`, `reindex`, `eq_bigr`: 7 of the 19) are higher order and
out of reach of both.  Not run: the merge of meson-boostfix needs a
rebuild of meson, which waits for the end of the replay (one Rocq job at
a time).

## Failure causes measured by meson_why (sample)

In progress: `meson_why` on a sample of the failed goals runs after the
replay (one Rocq job at a time).
