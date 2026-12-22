# Transcription of Hagemeier & Kirst, IEL meta-theory (branch extension)

Note: the files were later moved to `meson/iel/` without the `iel_` prefix
(`iel_sc.v` became `iel/sc.v`), then to the top-level directory
`epistemic-logic/` (logical name `EpistemicLogic`, `iel_sc.v` is now
`epistemic-logic/sc.v`).  This log keeps the old names.

Files are developed as `meson/iel_*.v` (the rocq-mcp server only sees
directories that existed when it started) and moved to `meson/iel/` at the
end.

Sizes are `coqwc` spec/proof lines (comments excluded), ours vs theirs.

| component | their files | ours | status | time | ours | theirs |
|---|---|---|---|---|---|---|
| syntax, countability | forms.v, gentree.v | iel_forms.v | [x] | 0h10 | 77/5 | 477/554 |
| natural deduction | nd.v | iel_nd.v | [x] | 0h50 | 141/260 | 183/418 |
| models, soundness | models.v | iel_models.v | [x] | 0h15 | 46/43 | 45/51 |
| classical completeness, LEM, MP | modelsClassicalCompleteness.v, modelsMPCompleteness.v | iel_classical.v | [x] | 0h40 | 69/95 | 137/401 |
| sequent calculus, cut elimination | decidability.v (1st half) | iel_sc.v | [x] | 0h18 | 128/348 | 192/399 (whole file) |
| decidability | decidability.v (2nd half) | iel_decide.v | [x] | 0h06 | 86/137 | (in line above) |
| constructive completeness, FMP | constructiveCompleteness.v | iel_fmp.v | [x] | 0h08 | 110/214 | 106/426 |
| semantic cut elimination | semanticCutElimination.v | iel_semcut.v | [x] | 0h05 | 59/128 | 47/188 |
| permutation calculus, syntactic cut | permutationScIEL.v, structuralProperties.v, Permutations.v | iel_perm.v | [x] | 0h07 | 89/162 | 301/1358 |
| K: sequent calculus, cut, decidability | decidabilityK.v | iel_gk3c.v | [x] | 0h20 | 141/376 | 116/362 |
| K: ND, models, completeness | completenessK.v, modelsK.v | iel_ndc.v | [x] | 0h12 | 161/337 | 255/593 |
| K: multiset calculus lk | permutationSCforK.v, structuralProperties.v (generic half) | iel_lk.v | [x] | 0h15 | 122/246 | 123/644 + part of 23/177 |
| KT, KD (Hilbert systems) | kt.v, kd.v | iel_hilbert.v (one file, parametrised by the logic; their 3 admitted lemmas proved) | [x] | 0h07 | 185/253 | 296/629 |
| embeddings, misc | embeddingCoq.v, embeddingIPC.v, percival.v, finiteness.v, toolbox.v, summary.v | iel_misc.v | [x] | 0h10 | 97/92 | 152/171 (+ summary.v 17/0) |

Total: ours 1511/2696 (14 files), theirs 2430/6194 (23 files, summary.v
left out).  All 460 lemmas closed under the global context (Print
Assumptions).  COMPARISON.md written.

Time spent before the first component: 0h40 (reading their 8600 lines and
the paper, server set-up).  Start 18:06, last commit 19:43.

Since 19:30 the finished files iel_models .. iel_ndc are cleaned by a
separate agent (branch meson-iel-clean); they are not edited here.

Remaining: move to `meson/iel/` and full make after the cleaner merges
(about 0h15).
