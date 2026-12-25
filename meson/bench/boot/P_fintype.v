From Meson Require Import MesonFO.
From mathcomp Require Import all_boot.
Lemma mathcomp_boot_fintype_enumT_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.enumT in exact t). Proof. meson [@mathcomp.boot.seq.filter_predT]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.enumT lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_enumT_lemmas.
Lemma mathcomp_boot_fintype_enum0_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.enum0 in exact t). Proof. meson [@mathcomp.boot.seq.filter_pred0]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.enum0 lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_enum0_lemmas.
Lemma mathcomp_boot_fintype_eq_enum_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.eq_enum in exact t). Proof. meson [@mathcomp.boot.seq.eq_filter]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.eq_enum lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_eq_enum_lemmas.
Lemma mathcomp_boot_fintype_eq_card_trans_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.eq_card_trans in exact t). Proof. meson [@mathcomp.boot.fintype.eq_card]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.eq_card_trans lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_eq_card_trans_lemmas.
Lemma mathcomp_boot_fintype_cardT_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.cardT in exact t). Proof. meson [@mathcomp.boot.fintype.cardE]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.cardT lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_cardT_lemmas.
Lemma mathcomp_boot_fintype_eq_card0_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.eq_card0 in exact t). Proof. meson [@mathcomp.boot.fintype.card0; @mathcomp.boot.fintype.eq_card_trans]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.eq_card0 lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_eq_card0_lemmas.
Lemma mathcomp_boot_fintype_eq_cardT_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.eq_cardT in exact t). Proof. meson [@mathcomp.boot.fintype.cardT; @mathcomp.boot.fintype.eq_card_trans]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.eq_cardT lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_eq_cardT_lemmas.
Lemma mathcomp_boot_fintype_eq_card1_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.eq_card1 in exact t). Proof. meson [@mathcomp.boot.fintype.card1; @mathcomp.boot.fintype.eq_card_trans]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.eq_card1 lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_eq_card1_lemmas.
Lemma mathcomp_boot_fintype_max_card_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.max_card in exact t). Proof. meson [@mathcomp.boot.fintype.cardC; @Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.ssrnat.leq_addr]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.max_card lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_max_card_lemmas.
Lemma mathcomp_boot_fintype_subxx_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.subxx in exact t). Proof. meson [@mathcomp.boot.fintype.subxx_hint]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.subxx lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_subxx_lemmas.
Lemma mathcomp_boot_fintype_properE_alone : ltac:(let t := type of @mathcomp.boot.fintype.properE in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.properE alone". Abort.
Print Assumptions mathcomp_boot_fintype_properE_alone.
Lemma mathcomp_boot_fintype_disjointFl_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.disjointFl in exact t). Proof. meson [@mathcomp.boot.fintype.disjointFr; @mathcomp.boot.fintype.disjoint_sym]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.disjointFl lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_disjointFl_lemmas.
Lemma mathcomp_boot_fintype_disjointW_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.disjointW in exact t). Proof. meson [@mathcomp.boot.fintype.disjointWl; @mathcomp.boot.fintype.disjointWr]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.disjointW lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_disjointW_lemmas.
Lemma mathcomp_boot_fintype_disjoint0_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.disjoint0 in exact t). Proof. meson [@Corelib.ssr.ssrfun.frefl; @mathcomp.boot.fintype.pred0P]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.disjoint0 lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_disjoint0_lemmas.
Lemma mathcomp_boot_fintype_disjoint_cons_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.disjoint_cons in exact t). Proof. meson [@mathcomp.boot.fintype.disjointU1]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.disjoint_cons lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_disjoint_cons_lemmas.
Lemma mathcomp_boot_fintype_eq_existsb_in_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.eq_existsb_in in exact t). Proof. meson [@Corelib.ssr.ssrbool.andb_id2l; @mathcomp.boot.fintype.eq_existsb]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.eq_existsb_in lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_eq_existsb_in_lemmas.
Lemma mathcomp_boot_fintype_eq_forallb_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.eq_forallb in exact t). Proof. meson [@mathcomp.boot.fintype.eq_existsb; @Corelib.ssr.ssrbool.negb_inj]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.eq_forallb lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_eq_forallb_lemmas.
Lemma mathcomp_boot_fintype_negb_forall_alone : ltac:(let t := type of @mathcomp.boot.fintype.negb_forall in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.negb_forall alone". Abort.
Print Assumptions mathcomp_boot_fintype_negb_forall_alone.
Lemma mathcomp_boot_fintype_negb_forall_in_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.negb_forall_in in exact t). Proof. meson [@mathcomp.boot.fintype.eq_existsb; @Corelib.ssr.ssrbool.negb_imply]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.negb_forall_in lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_negb_forall_in_lemmas.
Lemma mathcomp_boot_fintype_negb_exists_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.negb_exists in exact t). Proof. meson [@mathcomp.boot.fintype.eq_existsb; @Corelib.ssr.ssrfun.esym; @Corelib.ssr.ssrbool.negbK; @Corelib.ssr.ssrbool.negbLR]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.negb_exists lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_negb_exists_lemmas.
Lemma mathcomp_boot_fintype_eq_injectiveb_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.eq_injectiveb in exact t). Proof. meson [@mathcomp.boot.fintype.eq_dinjectiveb]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.eq_injectiveb lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_eq_injectiveb_lemmas.
Lemma mathcomp_boot_fintype_size_codom_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.size_codom in exact t). Proof. meson [@mathcomp.boot.fintype.size_image]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.size_codom lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_size_codom_lemmas.
Lemma mathcomp_boot_fintype_codomE_alone : ltac:(let t := type of @mathcomp.boot.fintype.codomE in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.codomE alone". Abort.
Print Assumptions mathcomp_boot_fintype_codomE_alone.
Lemma mathcomp_boot_fintype_in_iinv_f_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.in_iinv_f in exact t). Proof. meson [@mathcomp.boot.fintype.f_iinv; @Corelib.ssr.ssrbool.inPhantom; @mathcomp.boot.fintype.mem_iinv]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.in_iinv_f lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_in_iinv_f_lemmas.
Lemma mathcomp_boot_fintype_preim_iinv_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.preim_iinv in exact t). Proof. meson [@mathcomp.boot.fintype.f_iinv]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.preim_iinv lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_preim_iinv_lemmas.
Lemma mathcomp_boot_fintype_pre_image_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.pre_image in exact t). Proof. meson [@Corelib.ssr.ssrbool.in_simpl; @mathcomp.boot.fintype.mem_image]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.pre_image lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_pre_image_lemmas.
Lemma mathcomp_boot_fintype_image_iinv_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.image_iinv in exact t). Proof. meson [@mathcomp.boot.fintype.f_iinv; @mathcomp.boot.fintype.mem_image]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.image_iinv lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_image_iinv_lemmas.
Lemma mathcomp_boot_fintype_card_image_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.card_image in exact t). Proof. meson [@mathcomp.boot.fintype.card_in_image; @Corelib.ssr.ssrbool.in2W]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.card_image lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_card_image_lemmas.
Lemma mathcomp_boot_fintype_card_codom_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.card_codom in exact t). Proof. meson [@mathcomp.boot.fintype.card_image]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.card_codom lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_card_codom_lemmas.
Lemma mathcomp_boot_fintype_leq_card_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.leq_card in exact t). Proof. meson [@Corelib.ssr.ssrbool.in2W; @mathcomp.boot.fintype.leq_card_in]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.leq_card lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_leq_card_lemmas.
Lemma mathcomp_boot_fintype_injF_onto_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.injF_onto in exact t). Proof. meson [@mathcomp.boot.fintype.inj_card_onto; @mathcomp.boot.ssrnat.leqnn]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.injF_onto lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_injF_onto_lemmas.
Lemma mathcomp_boot_fintype_invF_f_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.invF_f in exact t). Proof. meson [@mathcomp.boot.fintype.iinv_f; @mathcomp.boot.fintype.injF_onto]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.invF_f lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_invF_f_lemmas.
Lemma mathcomp_boot_fintype_f_invF_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.f_invF in exact t). Proof. meson [@mathcomp.boot.fintype.f_iinv; @mathcomp.boot.fintype.injF_onto]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.f_invF lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_f_invF_lemmas.
Lemma mathcomp_boot_fintype_injF_bij_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.injF_bij in exact t). Proof. meson [@mathcomp.boot.fintype.inj_card_bij; @mathcomp.boot.ssrnat.leqnn]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.injF_bij lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_injF_bij_lemmas.
Lemma mathcomp_boot_fintype_canF_sym_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.canF_sym in exact t). Proof. meson [@Corelib.ssr.ssrfun.bij_can_sym; @Corelib.ssr.ssrfun.can_inj; @mathcomp.boot.fintype.injF_bij]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.canF_sym lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_canF_sym_lemmas.
Lemma mathcomp_boot_fintype_canF_LR_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.canF_LR in exact t). Proof. meson [@mathcomp.boot.fintype.canF_sym; @Corelib.ssr.ssrfun.canLR]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.canF_LR lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_canF_LR_lemmas.
Lemma mathcomp_boot_fintype_canF_RL_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.canF_RL in exact t). Proof. meson [@mathcomp.boot.fintype.canF_sym; @Corelib.ssr.ssrfun.canRL]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.canF_RL lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_canF_RL_lemmas.
Lemma mathcomp_boot_fintype_canF_eq_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.canF_eq in exact t). Proof. meson [@mathcomp.boot.eqtype.can2_eq; @mathcomp.boot.fintype.canF_sym]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.canF_eq lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_canF_eq_lemmas.
Lemma mathcomp_boot_fintype_canF_invF_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.canF_invF in exact t). Proof. meson [@Corelib.ssr.ssrfun.canLR; @Corelib.ssr.ssrfun.can_inj; @mathcomp.boot.fintype.f_invF]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.canF_invF lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_canF_invF_lemmas.
Lemma mathcomp_boot_fintype_eq_codom_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.eq_codom in exact t). Proof. meson [@mathcomp.boot.fintype.eq_image]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.eq_codom lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_eq_codom_lemmas.
Lemma mathcomp_boot_fintype_unit_enumP_alone : ltac:(let t := type of @mathcomp.boot.fintype.unit_enumP in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.unit_enumP alone". Abort.
Print Assumptions mathcomp_boot_fintype_unit_enumP_alone.
Lemma mathcomp_boot_fintype_eq_card_sub_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.eq_card_sub in exact t). Proof. meson [@mathcomp.boot.fintype.card_sub; @mathcomp.boot.fintype.eq_card_trans]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.eq_card_sub lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_eq_card_sub_lemmas.
Lemma mathcomp_boot_fintype_card_sig_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.card_sig in exact t). Proof. meson [@mathcomp.boot.fintype.card_sub]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.card_sig lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_card_sig_lemmas.
Lemma mathcomp_boot_fintype_ord_inj_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.ord_inj in exact t). Proof. meson [@mathcomp.boot.eqtype.val_inj]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.ord_inj lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_ord_inj_lemmas.
Lemma mathcomp_boot_fintype_ord_enum_uniq_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.ord_enum_uniq in exact t). Proof. meson [@mathcomp.boot.seq.iota_uniq; @Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.seq.pmap_sub_uniq]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.ord_enum_uniq lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_ord_enum_uniq_lemmas.
Lemma mathcomp_boot_fintype_nth_ord_enum_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.nth_ord_enum in exact t). Proof. meson [@mathcomp.boot.fintype.ltn_ord; @mathcomp.boot.fintype.nth_enum_ord; @mathcomp.boot.eqtype.val_inj]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.nth_ord_enum lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_nth_ord_enum_lemmas.
Lemma mathcomp_boot_fintype_widen_ord_proof_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.widen_ord_proof in exact t). Proof. meson [@mathcomp.boot.ssrnat.leq_trans; @mathcomp.boot.fintype.ltn_ord]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.widen_ord_proof lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_widen_ord_proof_lemmas.
Lemma mathcomp_boot_fintype_cast_ord_proof_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.cast_ord_proof in exact t). Proof. meson [@mathcomp.boot.fintype.ltn_ord]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.cast_ord_proof lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_cast_ord_proof_lemmas.
Lemma mathcomp_boot_fintype_cast_ord_id_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.cast_ord_id in exact t). Proof. meson [@mathcomp.boot.eqtype.val_inj]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.cast_ord_id lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_cast_ord_id_lemmas.
Lemma mathcomp_boot_fintype_cast_ord_comp_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.cast_ord_comp in exact t). Proof. meson [@Corelib.ssr.ssrfun.etrans; @mathcomp.boot.eqtype.val_inj]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.cast_ord_comp lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_cast_ord_comp_lemmas.
Lemma mathcomp_boot_fintype_cast_ordK_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.cast_ordK in exact t). Proof. meson [@Corelib.ssr.ssrfun.esym; @mathcomp.boot.eqtype.val_inj]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.cast_ordK lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_cast_ordK_lemmas.
Lemma mathcomp_boot_fintype_cast_ordKV_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.cast_ordKV in exact t). Proof. meson [@Corelib.ssr.ssrfun.esym; @mathcomp.boot.eqtype.val_inj]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.cast_ordKV lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_cast_ordKV_lemmas.
Lemma mathcomp_boot_fintype_cast_ord_inj_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.cast_ord_inj in exact t). Proof. meson [@Corelib.ssr.ssrfun.can_inj; @mathcomp.boot.fintype.cast_ordK; @Corelib.ssr.ssrfun.esym]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.cast_ord_inj lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_cast_ord_inj_lemmas.
Lemma mathcomp_boot_fintype_ordS_inj_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.ordS_inj in exact t). Proof. meson [@Corelib.ssr.ssrfun.bij_inj; @mathcomp.boot.fintype.ordS_bij]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.ordS_inj lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_ordS_inj_lemmas.
Lemma mathcomp_boot_fintype_ord_pred_inj_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.ord_pred_inj in exact t). Proof. meson [@Corelib.ssr.ssrfun.bij_inj; @mathcomp.boot.fintype.ord_pred_bij]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.ord_pred_inj lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_ord_pred_inj_lemmas.
Lemma mathcomp_boot_fintype_rev_ord_inj_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.rev_ord_inj in exact t). Proof. meson [@Corelib.ssr.ssrfun.inv_inj; @mathcomp.boot.fintype.rev_ordK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.rev_ord_inj lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_rev_ord_inj_lemmas.
Lemma mathcomp_boot_fintype_nth_codom_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.nth_codom in exact t). Proof. meson [@mathcomp.boot.fintype.nth_image]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.nth_codom lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_nth_codom_lemmas.
Lemma mathcomp_boot_fintype_enum_rankK_in_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.enum_rankK_in in exact t). Proof. meson [@Corelib.ssr.ssrbool.inPhantom; @mathcomp.boot.fintype.nth_enum_rank_in]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.enum_rankK_in lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_enum_rankK_in_lemmas.
Lemma mathcomp_boot_fintype_enum_valK_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.enum_valK in exact t). Proof. meson [@mathcomp.boot.fintype.enum_valK_in]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.enum_valK lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_enum_valK_lemmas.
Lemma mathcomp_boot_fintype_enum_rank_inj_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.enum_rank_inj in exact t). Proof. meson [@Corelib.ssr.ssrfun.can_inj; @mathcomp.boot.fintype.enum_rankK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.enum_rank_inj lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_enum_rank_inj_lemmas.
Lemma mathcomp_boot_fintype_bumpS_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.bumpS in exact t). Proof. meson [@mathcomp.boot.ssrnat.addnS]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.bumpS lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_bumpS_lemmas.
Lemma mathcomp_boot_fintype_leq_bump2_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.leq_bump2 in exact t). Proof. meson [@mathcomp.boot.fintype.bumpK; @mathcomp.boot.fintype.leq_bump]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.leq_bump2 lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_leq_bump2_lemmas.
Lemma mathcomp_boot_fintype_neq_lift_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.neq_lift in exact t). Proof. meson [@mathcomp.boot.fintype.neq_bump]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.neq_lift lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_neq_lift_lemmas.
Lemma mathcomp_boot_fintype_eq_liftF_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.eq_liftF in exact t). Proof. meson [@Corelib.ssr.ssrbool.negbTE; @mathcomp.boot.fintype.neq_lift]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.eq_liftF lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_eq_liftF_lemmas.
Lemma mathcomp_boot_fintype_lift_eqF_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.lift_eqF in exact t). Proof. meson [@mathcomp.boot.fintype.eq_liftF; @mathcomp.boot.eqtype.eq_sym]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.lift_eqF lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_lift_eqF_lemmas.
Lemma mathcomp_boot_fintype_rshift_subproof_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.rshift_subproof in exact t). Proof. meson [@mathcomp.boot.ssrnat.ltn_add2l; @mathcomp.boot.fintype.ltn_ord]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.rshift_subproof lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_rshift_subproof_lemmas.
Lemma mathcomp_boot_fintype_eq_lshift_alone : ltac:(let t := type of @mathcomp.boot.fintype.eq_lshift in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.eq_lshift alone". Abort.
Print Assumptions mathcomp_boot_fintype_eq_lshift_alone.
Lemma mathcomp_boot_fintype_eq_lshift_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.eq_lshift in exact t). Proof. meson [@mathcomp.boot.eqtype.inj_eq; @mathcomp.boot.fintype.lshift_inj]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.eq_lshift lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_eq_lshift_lemmas.
Lemma mathcomp_boot_fintype_eq_rshift_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.eq_rshift in exact t). Proof. meson [@mathcomp.boot.eqtype.inj_eq; @mathcomp.boot.fintype.rshift_inj]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.eq_rshift lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_eq_rshift_lemmas.
Lemma mathcomp_boot_fintype_eq_rlshift_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.eq_rlshift in exact t). Proof. meson [@mathcomp.boot.fintype.eq_lrshift; @mathcomp.boot.eqtype.eq_sym]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.eq_rlshift lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_eq_rlshift_lemmas.
Lemma mathcomp_boot_fintype_sub_ord_proof_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.sub_ord_proof in exact t). Proof. meson [@Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.ssrnat.leq_subr; @mathcomp.boot.ssrnat.ltnS]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.sub_ord_proof lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_sub_ord_proof_lemmas.
Lemma mathcomp_boot_fintype_sub_ordK_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.sub_ordK in exact t). Proof. meson [@Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.fintype.leq_ord; @mathcomp.boot.ssrnat.subKn]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.sub_ordK lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_sub_ordK_lemmas.
Lemma mathcomp_boot_fintype_lift0_alone : ltac:(let t := type of @mathcomp.boot.fintype.lift0 in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.lift0 alone". Abort.
Print Assumptions mathcomp_boot_fintype_lift0_alone.
Lemma mathcomp_boot_fintype_eq_card_prod_lemmas : ltac:(let t := type of @mathcomp.boot.fintype.eq_card_prod in exact t). Proof. meson [@mathcomp.boot.fintype.card_prod; @mathcomp.boot.fintype.eq_card_trans]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fintype.eq_card_prod lemmas". Abort.
Print Assumptions mathcomp_boot_fintype_eq_card_prod_lemmas.
