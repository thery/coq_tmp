# Transcription of Hagemeier & Kirst, IEL meta-theory (branch extension)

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
| K: multiset calculus lk | permutationSCforK.v | | [ ] | | | 123/644 |
| KT, KD (Hilbert systems) | kt.v, kd.v | | [ ] | | | 296/629 |
| embeddings, misc | embeddingCoq.v, embeddingIPC.v, percival.v, finiteness.v, toolbox.v, summary.v | | [ ] | | | 169/171 |

Total so far: ours 1107/2105, theirs for the same components about
1860/4750 (forms+gentree, nd, models, classical, decidability,
constructiveCompleteness, semcut, perm, decidabilityK, completenessK,
modelsK).

Time spent before the first component: 0h40 (reading their 8600 lines and
the paper, server set-up).  Start 18:06, last commit 19:24.

Remaining (estimate from the measured 5-20 min per component):
permutationSCforK 0h20, kt+kd 0h40 (Hilbert systems, their admitted
deduction theorem to prove), embeddings/misc 0h15, line-length clean-up,
move to `meson/iel/`, full make 0h20, COMPARISON.md and Print Assumptions
0h25.  About 2h in total.
