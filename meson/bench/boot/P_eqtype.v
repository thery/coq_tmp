From Meson Require Import MesonFO.
From mathcomp Require Import all_boot.
Lemma mathcomp_boot_eqtype_eqE_alone : ltac:(let t := type of @mathcomp.boot.eqtype.eqE in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.eqE alone". Abort.
Print Assumptions mathcomp_boot_eqtype_eqE_alone.
Lemma mathcomp_boot_eqtype_eq_refl_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.eq_refl in exact t). Proof. meson [@mathcomp.boot.eqtype.eqP]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.eq_refl lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_eq_refl_lemmas.
Lemma mathcomp_boot_eqtype_contraTeq_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.contraTeq in exact t). Proof. meson [@Corelib.ssr.ssrbool.contraTT; @mathcomp.boot.eqtype.eqP]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.contraTeq lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_contraTeq_lemmas.
Lemma mathcomp_boot_eqtype_contraNeq_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.contraNeq in exact t). Proof. meson [@Corelib.ssr.ssrbool.contraNT; @mathcomp.boot.eqtype.eqP]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.contraNeq lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_contraNeq_lemmas.
Lemma mathcomp_boot_eqtype_contraFeq_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.contraFeq in exact t). Proof. meson [@mathcomp.boot.eqtype.contraNeq; @Corelib.ssr.ssrbool.negbT]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.contraFeq lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_contraFeq_lemmas.
Lemma mathcomp_boot_eqtype_contraPeq_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.contraPeq in exact t). Proof. meson [@mathcomp.boot.eqtype.contraTeq; @Corelib.ssr.ssrbool.isT]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.contraPeq lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_contraPeq_lemmas.
Lemma mathcomp_boot_eqtype_contra_not_eq_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.contra_not_eq in exact t). Proof. meson [@mathcomp.boot.eqtype.contraPeq]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.contra_not_eq lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_contra_not_eq_lemmas.
Lemma mathcomp_boot_eqtype_contra_not_neq_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.contra_not_neq in exact t). Proof. meson [@Corelib.ssr.ssrbool.contra_notN; @mathcomp.boot.eqtype.eqP]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.contra_not_neq lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_contra_not_neq_lemmas.
Lemma mathcomp_boot_eqtype_contraTneq_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.contraTneq in exact t). Proof. meson [@Corelib.ssr.ssrbool.contraTN; @mathcomp.boot.eqtype.eqP]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.contraTneq lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_contraTneq_lemmas.
Lemma mathcomp_boot_eqtype_contraNneq_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.contraNneq in exact t). Proof. meson [@Corelib.ssr.ssrbool.contraNN; @mathcomp.boot.eqtype.eqP]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.contraNneq lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_contraNneq_lemmas.
Lemma mathcomp_boot_eqtype_contraFneq_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.contraFneq in exact t). Proof. meson [@mathcomp.boot.eqtype.contraNneq; @Corelib.ssr.ssrbool.negbT]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.contraFneq lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_contraFneq_lemmas.
Lemma mathcomp_boot_eqtype_contraPneq_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.contraPneq in exact t). Proof. meson [@Corelib.ssr.ssrbool.contraPN; @mathcomp.boot.eqtype.eqP]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.contraPneq lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_contraPneq_lemmas.
Lemma mathcomp_boot_eqtype_contra_eqN_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.contra_eqN in exact t). Proof. meson [@Corelib.ssr.ssrbool.contraL; @mathcomp.boot.eqtype.eqP]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.contra_eqN lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_contra_eqN_lemmas.
Lemma mathcomp_boot_eqtype_contra_eqT_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.contra_eqT in exact t). Proof. meson [@Corelib.ssr.ssrbool.contraLR; @mathcomp.boot.eqtype.eqP]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.contra_eqT lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_contra_eqT_lemmas.
Lemma mathcomp_boot_eqtype_contra_eq_not_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.contra_eq_not in exact t). Proof. meson [@Corelib.ssr.ssrbool.contraTnot; @mathcomp.boot.eqtype.eqP]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.contra_eq_not lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_contra_eq_not_lemmas.
Lemma mathcomp_boot_eqtype_contra_eq_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.contra_eq in exact t). Proof. meson [@mathcomp.boot.eqtype.contraTeq; @mathcomp.boot.eqtype.eqP]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.contra_eq lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_contra_eq_lemmas.
Lemma mathcomp_boot_eqtype_contra_eq_neq_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.contra_eq_neq in exact t). Proof. meson [@mathcomp.boot.eqtype.contra_eqN; @mathcomp.boot.eqtype.eqP]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.contra_eq_neq lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_contra_eq_neq_lemmas.
Lemma mathcomp_boot_eqtype_ifN_eq_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.ifN_eq in exact t). Proof. meson [@Corelib.ssr.ssrbool.ifN]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.ifN_eq lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_ifN_eq_lemmas.
Lemma mathcomp_boot_eqtype_ifN_eqC_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.ifN_eqC in exact t). Proof. meson [@mathcomp.boot.eqtype.eq_sym; @Corelib.ssr.ssrbool.ifN]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.ifN_eqC lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_ifN_eqC_lemmas.
Lemma mathcomp_boot_eqtype_eq_axiomK_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.eq_axiomK in exact t). Proof. meson [@mathcomp.boot.eqtype.eq_irrelevance]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.eq_axiomK lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_eq_axiomK_lemmas.
Lemma mathcomp_boot_eqtype_eqbE_alone : ltac:(let t := type of @mathcomp.boot.eqtype.eqbE in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.eqbE alone". Abort.
Print Assumptions mathcomp_boot_eqtype_eqbE_alone.
Lemma mathcomp_boot_eqtype_bool_irrelevance_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.bool_irrelevance in exact t). Proof. meson [@mathcomp.boot.eqtype.eq_irrelevance]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.bool_irrelevance lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_bool_irrelevance_lemmas.
Lemma mathcomp_boot_eqtype_negb_add_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.negb_add in exact t). Proof. meson [@Corelib.ssr.ssrbool.addNb]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.negb_add lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_negb_add_lemmas.
Lemma mathcomp_boot_eqtype_negb_eqb_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.negb_eqb in exact t). Proof. meson [@Corelib.ssr.ssrbool.addNb; @Corelib.ssr.ssrbool.negbK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.negb_eqb lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_negb_eqb_lemmas.
Lemma mathcomp_boot_eqtype_eqb_id_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.eqb_id in exact t). Proof. meson [@mathcomp.boot.eqtype.eq_sym]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.eqb_id lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_eqb_id_lemmas.
Lemma mathcomp_boot_eqtype_eqbF_neg_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.eqbF_neg in exact t). Proof. meson [@mathcomp.boot.eqtype.eq_sym]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.eqbF_neg lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_eqbF_neg_lemmas.
Lemma mathcomp_boot_eqtype_pred1E_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.pred1E in exact t). Proof. meson [@mathcomp.boot.eqtype.eq_sym]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.pred1E lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_pred1E_lemmas.
Lemma mathcomp_boot_eqtype_predU1l_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.predU1l in exact t). Proof. meson [@mathcomp.boot.eqtype.eq_refl; @Corelib.ssr.ssrbool.is_true_true]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.predU1l lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_predU1l_lemmas.
Lemma mathcomp_boot_eqtype_predU1r_l1 : ltac:(let t := type of @mathcomp.boot.eqtype.predU1r in exact t). Proof. meson. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.predU1r l1". Abort.
Print Assumptions mathcomp_boot_eqtype_predU1r_l1.
Lemma mathcomp_boot_eqtype_predU1r_alone : ltac:(let t := type of @mathcomp.boot.eqtype.predU1r in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.predU1r alone". Abort.
Print Assumptions mathcomp_boot_eqtype_predU1r_alone.
Lemma mathcomp_boot_eqtype_predU1r_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.predU1r in exact t). Proof. meson [@Corelib.ssr.ssrbool.is_true_true; @Corelib.ssr.ssrbool.orbT]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.predU1r lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_predU1r_lemmas.
Lemma mathcomp_boot_eqtype_can_eq_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.can_eq in exact t). Proof. meson [@Corelib.ssr.ssrfun.can_inj; @mathcomp.boot.eqtype.inj_eq]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.can_eq lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_can_eq_lemmas.
Lemma mathcomp_boot_eqtype_bij_eq_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.bij_eq in exact t). Proof. meson [@Corelib.ssr.ssrfun.bij_inj; @mathcomp.boot.eqtype.inj_eq]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.bij_eq lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_bij_eq_lemmas.
Lemma mathcomp_boot_eqtype_can2_eq_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.can2_eq in exact t). Proof. meson [@mathcomp.boot.eqtype.can_eq]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.can2_eq lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_can2_eq_lemmas.
Lemma mathcomp_boot_eqtype_can_in_eq_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.can_in_eq in exact t). Proof. meson [@Corelib.ssr.ssrbool.can_in_inj; @Corelib.ssr.ssrbool.inPhantom; @mathcomp.boot.eqtype.inj_in_eq]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.can_in_eq lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_can_in_eq_lemmas.
Lemma mathcomp_boot_eqtype_inv_eq_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.inv_eq in exact t). Proof. meson [@mathcomp.boot.eqtype.can2_eq]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.inv_eq lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_inv_eq_lemmas.
Lemma mathcomp_boot_eqtype_SubK_subproof_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.SubK_subproof in exact t). Proof. meson [@mathcomp.boot.eqtype.isSub.SubK_subproof]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.SubK_subproof lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_SubK_subproof_lemmas.
Lemma mathcomp_boot_eqtype_vrefl_alone : ltac:(let t := type of @mathcomp.boot.eqtype.vrefl in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.vrefl alone". Abort.
Print Assumptions mathcomp_boot_eqtype_vrefl_alone.
Lemma mathcomp_boot_eqtype_vrefl_rect_alone : ltac:(let t := type of @mathcomp.boot.eqtype.vrefl_rect in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.vrefl_rect alone". Abort.
Print Assumptions mathcomp_boot_eqtype_vrefl_rect_alone.
Lemma mathcomp_boot_eqtype_vrefl_rect_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.vrefl_rect in exact t). Proof. meson [@mathcomp.boot.eqtype.vrefl]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.vrefl_rect lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_vrefl_rect_lemmas.
Lemma mathcomp_boot_eqtype_SubK_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.SubK in exact t). Proof. meson [@mathcomp.boot.eqtype.SubK_subproof]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.SubK lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_SubK_lemmas.
Lemma mathcomp_boot_eqtype_insubN_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.insubN in exact t). Proof. meson [@mathcomp.boot.eqtype.insubF; @Corelib.ssr.ssrbool.negPf]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.insubN lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_insubN_lemmas.
Lemma mathcomp_boot_eqtype_val_inj_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.val_inj in exact t). Proof. meson [@Corelib.ssr.ssrfun.pcan_inj; @mathcomp.boot.eqtype.valK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.val_inj lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_val_inj_lemmas.
Lemma mathcomp_boot_eqtype_innew_val_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.innew_val in exact t). Proof. meson [@mathcomp.boot.eqtype.SubK; @mathcomp.boot.eqtype.val_inj]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.innew_val lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_innew_val_lemmas.
Lemma mathcomp_boot_eqtype_pair_eqE_alone : ltac:(let t := type of @mathcomp.boot.eqtype.pair_eqE in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.pair_eqE alone". Abort.
Print Assumptions mathcomp_boot_eqtype_pair_eqE_alone.
Lemma mathcomp_boot_eqtype_xpair_eqE_alone : ltac:(let t := type of @mathcomp.boot.eqtype.xpair_eqE in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.xpair_eqE alone". Abort.
Print Assumptions mathcomp_boot_eqtype_xpair_eqE_alone.
Lemma mathcomp_boot_eqtype_untag_withK_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.untag_withK in exact t). Proof. meson [@mathcomp.boot.eqtype.eqP; @mathcomp.boot.eqtype.etaggedK; @mathcomp.boot.eqtype.valP; @mathcomp.boot.eqtype.val_inj]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.untag_withK lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_untag_withK_lemmas.
Lemma mathcomp_boot_eqtype_tag_eqE_alone : ltac:(let t := type of @mathcomp.boot.eqtype.tag_eqE in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.tag_eqE alone". Abort.
Print Assumptions mathcomp_boot_eqtype_tag_eqE_alone.
Lemma mathcomp_boot_eqtype_eq_tag_lemmas : ltac:(let t := type of @mathcomp.boot.eqtype.eq_tag in exact t). Proof. meson [@mathcomp.boot.eqtype.eqP]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.eq_tag lemmas". Abort.
Print Assumptions mathcomp_boot_eqtype_eq_tag_lemmas.
Lemma mathcomp_boot_eqtype_sum_eqE_alone : ltac:(let t := type of @mathcomp.boot.eqtype.sum_eqE in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.eqtype.sum_eqE alone". Abort.
Print Assumptions mathcomp_boot_eqtype_sum_eqE_alone.
