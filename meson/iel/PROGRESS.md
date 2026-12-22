# Transcription of Hagemeier & Kirst, IEL meta-theory (branch extension)

Files are developed as `meson/iel_*.v` (the rocq-mcp server only sees
directories that existed when it started) and moved to `meson/iel/` at the
end.

| component | their files | ours | status | time |
|---|---|---|---|---|
| syntax, countability | forms.v, gentree.v | iel_forms.v | [x] | 0h10 |
| natural deduction | nd.v | iel_nd.v | [x] | 0h50 |
| models, soundness | models.v | iel_models.v | [x] | 0h15 |
| classical completeness, LEM, MP | modelsClassicalCompleteness.v, modelsMPCompleteness.v | iel_classical.v | [x] | 0h40 |
| sequent calculus, cut elimination | decidability.v (1st half) | | [ ] | |
| decidability | decidability.v (2nd half) | | [ ] | |
| constructive completeness, FMP | constructiveCompleteness.v | | [ ] | |
| semantic cut elimination | semanticCutElimination.v | | [ ] | |
| permutation calculus, syntactic cut | permutationScIEL.v, structuralProperties.v, Permutations.v | | [ ] | |
| embeddings, misc | embeddingCoq.v, embeddingIPC.v, percival.v, finiteness.v, toolbox.v | | [ ] | |
| K: sequent calculi, cut, decidability | decidabilityK.v, permutationSCforK.v | | [ ] | |
| K: ND, completeness | completenessK.v, modelsK.v | | [ ] | |
| KT, KD | kt.v, kd.v | | [ ] | |

Time spent before the first component: 0h40 (reading their 8600 lines and
the paper, server set-up).
