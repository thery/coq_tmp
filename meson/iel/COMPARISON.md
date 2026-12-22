# Mathcomp transcription of Hagemeier & Kirst, IEL meta-theory

Original: C. Hagemeier and D. Kirst, "Constructive and Mechanised
Meta-Theory of IEL and Similar Modal Logics", Coq development
(github uds-psl/intuitionistic-epistemic-logic, branch `extension`,
Coq 8.13).  Their repository has no licence: this is a private, local
comparison, not to be published.

Ours: `meson/iel_*.v` (to be moved to `meson/iel/`), Rocq 9.1 and
mathcomp, ssreflect style.  All 460 lemmas of the 14 files are closed
under the global context (`Print Assumptions`, no axiom).  The
completeness of KT/KD keeps their hypothesis `prf_dec` (decidability of
the Hilbert system) as a section hypothesis, as they do.

Sizes below are measured before the cleaning pass done by another agent
on `iel_models` .. `iel_ndc` (branch `meson-iel-clean`).

## 1. Main theorems

The 57 names below are those of their files that are linked from the
paper or their `summary.v`.  Every one has a counterpart.

| their file | their name | ours (file: name) | difference of form |
|---|---|---|---|
| forms | form_eq_dec | iel_forms: form_eq_dec | from the `countType` instance |
| forms | decode_surj | iel_forms: decode_surj | `decode` is `unpickle` |
| models | eval_monotone | iel_models: eval_monotone | |
| modelsClassicalCompleteness | ndSound | iel_models: ndSound | |
| modelsClassicalCompleteness | ndConsistent | iel_models: ndConsistent | |
| modelsClassicalCompleteness | StrongCompleteness | iel_classical: StrongCompleteness | |
| modelsClassicalCompleteness | entailmentBotDN, st2lem, ste2fs, fstab2LEM, fenum2MP | iel_classical: same names | |
| decidability | genhW | iel_sc: genhW | |
| decidability | inversionAnd | iel_sc: inversionAnd | |
| decidability | genDPCut | iel_sc: gen_cut | cut by induction on the cut formula, then on derivations; no heights, no `le_wf_ind` |
| decidability | ndgen_iff | iel_sc: ndgen_iff | |
| decidability | disjunction_SC, disjunction_ND | iel_sc: same names | |
| decidability | gen_lambda, lambda_gen | iel_decide: same names | `Lambda` is a mathcomp `fixset` on a finite type of goals |
| decidability | gen_dec | iel_decide: genP | `reflect (gen D G s) (genb D G s)` |
| decidability | ielg_dec | iel_decide: ndP | `reflect (nd D G s) (ndb D G s)` |
| constructiveCompleteness | extend_does_not_derive, extend_does_not_derive_imp, extend_locally_dclosed, extend_locally_prime | iel_fmp: same names | the extension is generic in the derivability predicate and reused for `gen` (iel_semcut) |
| constructiveCompleteness | Lindenbaum, truth_lemma, are_iel_models, completeness | iel_fmp: same names | worlds form a `finType` |
| constructiveCompleteness | canonicalFinite | iel_fmp: canonicalFinite | 2-line proof from `enum_val`/`enum_rank` |
| constructiveCompleteness | ielHasFmp | iel_fmp: ielHasFmp | |
| constructiveCompleteness | reflectionAdmissible | iel_fmp: reflectionAdmissible | |
| semanticCutElimination | completeness, semaCut, semaCut' | iel_semcut: same names | |
| decidabilityK | gk3c, gk3cW, inversionIL, cutElimination | iel_gk3c: same names | sets of formulas (`seq` up to membership) |
| decidabilityK | gk3c_dec | iel_gk3c: gk3c_dec (and the view gk3cP) | own `fixset` procedure |
| completenessK | ndc, gk3c_ndcG, ndc_gk3cCut, gk3cCut_iff_ndc | iel_ndc: same names | |
| completenessK | ndc_dec | iel_ndc: ndc_dec (and the view ndcP) | |
| completenessK | Models (section) | iel_ndc: kmodel, evalK, entailsK | `Record`, not a type class |
| completenessK | canonical, Lindenbaum, truth_lemma, completeness | iel_ndc: same names | |
| kt | completeness | iel_hilbert: completeness (L := KT) | kt.v and kd.v merged, parametrised by the logic |
| kd | completeness | iel_hilbert: completeness (L := KD) | idem |

The other lemmas keep their names when they have a counterpart.  Their
admitted lemmas are proved: `hilbert_dne`, `unK_in_iff`, `hil_exfalso`,
`a_does_not_matter` (kt.v; kd.v admits `hilbert_dne` and
`a_does_not_matter`); the `todoF : False` of kt.v is not needed.

## 2. Sizes (coqwc spec/proof, comments excluded)

| component | theirs (files) | theirs | ours (file) | ours |
|---|---|---|---|---|
| syntax, countability | forms.v, gentree.v | 477/554 | iel_forms.v | 77/5 |
| natural deduction | nd.v | 183/418 | iel_nd.v | 141/260 |
| models, soundness | models.v | 45/51 | iel_models.v | 46/43 |
| classical completeness | modelsClassicalCompleteness.v, modelsMPCompleteness.v | 137/401 | iel_classical.v | 69/95 |
| sequent calculus, decidability | decidability.v | 192/399 | iel_sc.v, iel_decide.v | 214/485 |
| constructive completeness, FMP | constructiveCompleteness.v | 106/426 | iel_fmp.v | 110/214 |
| semantic cut elimination | semanticCutElimination.v | 47/188 | iel_semcut.v | 59/128 |
| multiset calculus for IEL | permutationScIEL.v, structuralProperties.v, Permutations.v | 301/1358 | iel_perm.v | 89/162 |
| K: sequent calculus | decidabilityK.v | 116/362 | iel_gk3c.v | 141/376 |
| K: ND, completeness | completenessK.v, modelsK.v | 255/593 | iel_ndc.v | 161/337 |
| K: multiset calculus | permutationSCforK.v | 123/644 | iel_lk.v | 122/246 |
| KT, KD | kt.v, kd.v | 296/629 | iel_hilbert.v | 185/253 |
| misc | embeddingCoq.v, embeddingIPC.v, finiteness.v, percival.v, toolbox.v | 152/171 | iel_misc.v | 97/92 |
| total | 23 files (summary.v 17/0 left out) | 2430/6194 | 14 files | 1511/2696 |

Overall: 4207 lines against 8624, about half.  Their count does not
include the PslBase library they use (lists, `rep`, `power`, fixed
points `FCI`); ours does not include mathcomp.

Where the gain comes from, in decreasing size:
- the multiset calculi (perm, lk: 2769 lines to 619) are proved equal to
  the set calculi at the same height, so weakening, contraction,
  inversion and cut come from the set calculi; this is a design choice
  made possible by `perm_eq`/`perm_mem`, not a library result;
- countability (gentree.v, 1031 lines to 82) is mathcomp's `GenTree`
  and `Countable.copy`;
- kt.v and kd.v are merged (one file parametrised by the logic);
- `finType` worlds and `fixset` make finiteness and decidability short.

Where it does not: models (same size), the sequent calculus with its
decision procedure (591 lines to 699) and the K sequent calculus (478
to 517) are larger: the conversions between `seq` contexts and
`{set _}` of the finite subformula type (`rep`, `ctx`, `seq_sub`) and a
generic height-preserving inversion cost about as much as their list
proofs with PslBase automation.

## 3. Excerpts

Finiteness of the canonical model (theirs: lists of candidate theories
filtered by boolean checks `checkDCL`, `checkPrime`, `checkConsistent`,
about 100 lines; ours: worlds are a `finType`):

```coq
Lemma canonicalFinite D G A : finiteModel (canonical_model D G A).
Proof.
exists #|cworld D G A|, enum_val => w; exists (enum_rank w).
by rewrite enum_rankK; split; apply: subxx.
Qed.
```

Inversion in the multiset calculus for K (theirs, `inversionAR1`,
33 lines by induction on the height with permutation solving; ours,
transported from the set calculus):

```coq
Lemma inversionAR1 h a b A B : lkh h A (a ∧ b :: B) -> lkh h A (a :: B).
Proof.
move=> /lkh_iff H; apply/lkh_iff/(inversionAR1h (t := b) (mem_head _ _)).
by apply: (gk3chW H) => // v; subs.
Qed.
```

Decidability (theirs: `FCI` fixed point on lists from PslBase with a
`dec` instance per rule, 135 lines for the section; ours: one step
function on a finite set of goals and mathcomp's `fixset`, but also the
`rep`/`ctx` glue between `seq` and `{set _}`):

```coq
Definition Lambda := fixset (fun X => [set g | step X g]).
Lemma genP D G s : reflect (gen D G s) (genb D G s).
```

Countability (theirs: gentree.v, 356/461 lines; ours: an encoding into
`GenTree.tree nat` and one line):

```coq
#[warnings="-redundant-canonical-projection"]
HB.instance Definition _ := Countable.copy form (can_type encK).
```

Hilbert systems: their kt.v and kd.v are two near copies of about
460 lines with admitted lemmas; ours is one file where the logic is a
parameter (`laxiom L p`, `frame L M`) and nothing is admitted.

## 4. Not transcribed

- `StrongQuasiCompleteness` of modelsMPCompleteness.v: open (stated
  without proof) in their development; only `Lindenbaum_stable` is
  transcribed.
- modelsK.v: their abandoned first attempt at K models, superseded in
  their own development by completenessK.v (which is transcribed).
- The boolean `check*` functions and `candidateList` of
  constructiveCompleteness.v: replaced by the `finType` of worlds.
- Permutations.v (the `psolve` solver) and gentree.v: replaced by
  mathcomp `perm_eq` lemmas and `GenTree`.
- summary.v: only `About`/`Check` commands; the table in section 1
  plays its role.
- `unK_decomp` and `le_wf_ind` (toolbox.v) are transcribed in iel_misc.v
  but not used: our `unK` is by definition `G ++ remNotK G`, and our cut
  elimination needs no lexicographic induction.
