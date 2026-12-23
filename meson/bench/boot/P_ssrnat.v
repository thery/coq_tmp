From Meson Require Import MesonFO.
From mathcomp Require Import all_boot.
Lemma mathcomp_boot_ssrnat_succnK_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.succnK in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.succnK alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_succnK_alone.
Lemma mathcomp_boot_ssrnat_eqnE_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.eqnE in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.eqnE alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_eqnE_alone.
Lemma mathcomp_boot_ssrnat_eqSS_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.eqSS in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.eqSS alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_eqSS_alone.
Lemma mathcomp_boot_ssrnat_nat_irrelevance_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.nat_irrelevance in exact t). Proof. meson [@mathcomp.boot.eqtype.eq_irrelevance]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.nat_irrelevance lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_nat_irrelevance_lemmas.
Lemma mathcomp_boot_ssrnat_addnE_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.addnE in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.addnE alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_addnE_alone.
Lemma mathcomp_boot_ssrnat_plusE_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.plusE in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.plusE alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_plusE_alone.
Lemma mathcomp_boot_ssrnat_add0n_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.add0n in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.add0n alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_add0n_alone.
Lemma mathcomp_boot_ssrnat_addSn_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.addSn in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.addSn alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_addSn_alone.
Lemma mathcomp_boot_ssrnat_add1n_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.add1n in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.add1n alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_add1n_alone.
Lemma mathcomp_boot_ssrnat_addSnnS_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.addSnnS in exact t). Proof. meson [@mathcomp.boot.ssrnat.addnS]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.addSnnS lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_addSnnS_lemmas.
Lemma mathcomp_boot_ssrnat_addn1_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.addn1 in exact t). Proof. meson [@mathcomp.boot.ssrnat.addnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.addn1 lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_addn1_lemmas.
Lemma mathcomp_boot_ssrnat_addnA_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.addnA in exact t). Proof. meson [@mathcomp.boot.ssrnat.addnC; @mathcomp.boot.ssrnat.addnCA]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.addnA lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_addnA_lemmas.
Lemma mathcomp_boot_ssrnat_addnAC_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.addnAC in exact t). Proof. meson [@mathcomp.boot.ssrnat.addnA; @mathcomp.boot.ssrnat.addnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.addnAC lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_addnAC_lemmas.
Lemma mathcomp_boot_ssrnat_addnCAC_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.addnCAC in exact t). Proof. meson [@mathcomp.boot.ssrnat.addnA; @mathcomp.boot.ssrnat.addnAC; @mathcomp.boot.ssrnat.addnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.addnCAC lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_addnCAC_lemmas.
Lemma mathcomp_boot_ssrnat_addnACl_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.addnACl in exact t). Proof. meson [@mathcomp.boot.ssrnat.addnC; @mathcomp.boot.ssrnat.addnCA]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.addnACl lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_addnACl_lemmas.
Lemma mathcomp_boot_ssrnat_addnACA_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.addnACA in exact t). Proof. meson [@mathcomp.boot.ssrnat.addnA; @mathcomp.boot.ssrnat.addnCA]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.addnACA lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_addnACA_lemmas.
Lemma mathcomp_boot_ssrnat_addn2_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.addn2 in exact t). Proof. meson [@mathcomp.boot.ssrnat.addnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.addn2 lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_addn2_lemmas.
Lemma mathcomp_boot_ssrnat_add2n_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.add2n in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.add2n alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_add2n_alone.
Lemma mathcomp_boot_ssrnat_addn3_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.addn3 in exact t). Proof. meson [@mathcomp.boot.ssrnat.addnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.addn3 lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_addn3_lemmas.
Lemma mathcomp_boot_ssrnat_add3n_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.add3n in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.add3n alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_add3n_alone.
Lemma mathcomp_boot_ssrnat_addn4_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.addn4 in exact t). Proof. meson [@mathcomp.boot.ssrnat.addnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.addn4 lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_addn4_lemmas.
Lemma mathcomp_boot_ssrnat_add4n_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.add4n in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.add4n alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_add4n_alone.
Lemma mathcomp_boot_ssrnat_subnE_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.subnE in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.subnE alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_subnE_alone.
Lemma mathcomp_boot_ssrnat_minusE_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.minusE in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.minusE alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_minusE_alone.
Lemma mathcomp_boot_ssrnat_sub0n_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.sub0n in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.sub0n alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_sub0n_alone.
Lemma mathcomp_boot_ssrnat_subSS_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.subSS in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.subSS alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_subSS_alone.
Lemma mathcomp_boot_ssrnat_addnK_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.addnK in exact t). Proof. meson [@mathcomp.boot.ssrnat.subn0; @mathcomp.boot.ssrnat.subnDr]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.addnK lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_addnK_lemmas.
Lemma mathcomp_boot_ssrnat_addKn_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.addKn in exact t). Proof. meson [@mathcomp.boot.ssrnat.addnC; @mathcomp.boot.ssrnat.addnK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.addKn lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_addKn_lemmas.
Lemma mathcomp_boot_ssrnat_subSnn_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.subSnn in exact t). Proof. meson [@mathcomp.boot.ssrnat.addnK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.subSnn lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_subSnn_lemmas.
Lemma mathcomp_boot_ssrnat_subnAC_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.subnAC in exact t). Proof. meson [@mathcomp.boot.ssrnat.addnC; @mathcomp.boot.ssrnat.subnDA]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.subnAC lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_subnAC_lemmas.
Lemma mathcomp_boot_ssrnat_subnS_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.subnS in exact t). Proof. meson [@mathcomp.boot.ssrnat.addn1; @mathcomp.boot.ssrnat.subn1; @mathcomp.boot.ssrnat.subnDA]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.subnS lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_subnS_lemmas.
Lemma mathcomp_boot_ssrnat_subSKn_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.subSKn in exact t). Proof. meson [@mathcomp.boot.ssrnat.subnS]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.subSKn lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_subSKn_lemmas.
Lemma mathcomp_boot_ssrnat_ltnS_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.ltnS in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.ltnS alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_ltnS_alone.
Lemma mathcomp_boot_ssrnat_ltn0_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.ltn0 in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.ltn0 alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_ltn0_alone.
Lemma mathcomp_boot_ssrnat_ltnSn_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.ltnSn in exact t). Proof. meson [@mathcomp.boot.ssrnat.leqnn]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.ltnSn lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_ltnSn_lemmas.
Lemma mathcomp_boot_ssrnat_eq_leq_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.eq_leq in exact t). Proof. meson [@mathcomp.boot.ssrnat.leqnn]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.eq_leq lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_eq_leq_lemmas.
Lemma mathcomp_boot_ssrnat_prednK_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.prednK in exact t). Proof. meson [@mathcomp.boot.ssrnat.ltn_predK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.prednK lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_prednK_lemmas.
Lemma mathcomp_boot_ssrnat_ltnNge_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.ltnNge in exact t). Proof. meson [@mathcomp.boot.ssrnat.leqNgt]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.ltnNge lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_ltnNge_lemmas.
Lemma mathcomp_boot_ssrnat_ltn_eqF_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.ltn_eqF in exact t). Proof. meson [@mathcomp.boot.eqtype.eq_sym; @mathcomp.boot.ssrnat.gtn_eqF]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.ltn_eqF lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_ltn_eqF_lemmas.
Lemma mathcomp_boot_ssrnat_ltnW_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.ltnW in exact t). Proof. meson [@mathcomp.boot.ssrnat.leq_trans; @mathcomp.boot.ssrnat.leqnSn]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.ltnW lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_ltnW_lemmas.
Lemma mathcomp_boot_ssrnat_leqW_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.leqW in exact t). Proof. meson [@mathcomp.boot.ssrnat.ltnW]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.leqW lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_leqW_lemmas.
Lemma mathcomp_boot_ssrnat_ltn_trans_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.ltn_trans in exact t). Proof. meson [@mathcomp.boot.ssrnat.leq_trans; @mathcomp.boot.ssrnat.ltnW]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.ltn_trans lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_ltn_trans_lemmas.
Lemma mathcomp_boot_ssrnat_ltnSE_l1 : ltac:(let t := type of @mathcomp.boot.ssrnat.ltnSE in exact t). Proof. meson. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.ltnSE l1". Abort.
Print Assumptions mathcomp_boot_ssrnat_ltnSE_l1.
Lemma mathcomp_boot_ssrnat_ltnSE_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.ltnSE in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.ltnSE alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_ltnSE_alone.
Lemma mathcomp_boot_ssrnat_lt_irrelevance_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.lt_irrelevance in exact t). Proof. meson [@mathcomp.boot.ssrnat.le_irrelevance]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.lt_irrelevance lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_lt_irrelevance_lemmas.
Lemma mathcomp_boot_ssrnat_ltn_add2l_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.ltn_add2l in exact t). Proof. meson [@mathcomp.boot.ssrnat.addnS; @mathcomp.boot.ssrnat.leq_add2l]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.ltn_add2l lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_ltn_add2l_lemmas.
Lemma mathcomp_boot_ssrnat_ltn_add2r_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.ltn_add2r in exact t). Proof. meson [@mathcomp.boot.ssrnat.leq_add2r]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.ltn_add2r lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_ltn_add2r_lemmas.
Lemma mathcomp_boot_ssrnat_leq_addr_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.leq_addr in exact t). Proof. meson [@mathcomp.boot.ssrnat.addnC; @Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.ssrnat.leq_addl]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.leq_addr lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_leq_addr_lemmas.
Lemma mathcomp_boot_ssrnat_ltn_addl_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.ltn_addl in exact t). Proof. meson [@Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.ssrnat.leq_addl; @mathcomp.boot.ssrnat.leq_trans]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.ltn_addl lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_ltn_addl_lemmas.
Lemma mathcomp_boot_ssrnat_ltn_addr_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.ltn_addr in exact t). Proof. meson [@Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.ssrnat.leq_addr; @mathcomp.boot.ssrnat.leq_trans]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.ltn_addr lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_ltn_addr_lemmas.
Lemma mathcomp_boot_ssrnat_subn_eq0_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.subn_eq0 in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.subn_eq0 alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_subn_eq0_alone.
Lemma mathcomp_boot_ssrnat_leq_subLR_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.leq_subLR in exact t). Proof. meson [@mathcomp.boot.ssrnat.subnDA; @mathcomp.boot.ssrnat.subn_eq0]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.leq_subLR lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_leq_subLR_lemmas.
Lemma mathcomp_boot_ssrnat_leq_subr_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.leq_subr in exact t). Proof. meson [@Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.ssrnat.leq_addl; @mathcomp.boot.ssrnat.leq_subLR]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.leq_subr lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_leq_subr_lemmas.
Lemma mathcomp_boot_ssrnat_subnK_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.subnK in exact t). Proof. meson [@mathcomp.boot.ssrnat.addnC; @mathcomp.boot.ssrnat.subnKC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.subnK lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_subnK_lemmas.
Lemma mathcomp_boot_ssrnat_subnBA_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.subnBA in exact t). Proof. meson [@mathcomp.boot.ssrnat.subnDr; @mathcomp.boot.ssrnat.subnK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.subnBA lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_subnBA_lemmas.
Lemma mathcomp_boot_ssrnat_subSn_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.subSn in exact t). Proof. meson [@mathcomp.boot.ssrnat.add1n; @mathcomp.boot.ssrnat.addnBA]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.subSn lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_subSn_lemmas.
Lemma mathcomp_boot_ssrnat_subnSK_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.subnSK in exact t). Proof. meson [@mathcomp.boot.ssrnat.subSn]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.subnSK lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_subnSK_lemmas.
Lemma mathcomp_boot_ssrnat_subnDAC_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.subnDAC in exact t). Proof. meson [@mathcomp.boot.ssrnat.addnC; @mathcomp.boot.ssrnat.subnDA]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.subnDAC lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_subnDAC_lemmas.
Lemma mathcomp_boot_ssrnat_addnBC_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.addnBC in exact t). Proof. meson [@mathcomp.boot.ssrnat.addnBn; @mathcomp.boot.ssrnat.addnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.addnBC lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_addnBC_lemmas.
Lemma mathcomp_boot_ssrnat_addnCB_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.addnCB in exact t). Proof. meson [@mathcomp.boot.ssrnat.addnBC; @mathcomp.boot.ssrnat.addnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.addnCB lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_addnCB_lemmas.
Lemma mathcomp_boot_ssrnat_subBnAC_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.subBnAC in exact t). Proof. meson [@mathcomp.boot.ssrnat.addnC; @mathcomp.boot.ssrnat.subnDA]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.subBnAC lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_subBnAC_lemmas.
Lemma mathcomp_boot_ssrnat_leq_sub_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.leq_sub in exact t). Proof. meson [@mathcomp.boot.ssrnat.leq_sub2l; @mathcomp.boot.ssrnat.leq_sub2r; @mathcomp.boot.ssrnat.leq_trans]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.leq_sub lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_leq_sub_lemmas.
Lemma mathcomp_boot_ssrnat_leq_subRL_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.leq_subRL in exact t). Proof. meson [@mathcomp.boot.ssrnat.leq_add2l; @mathcomp.boot.ssrnat.subnKC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.leq_subRL lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_leq_subRL_lemmas.
Lemma mathcomp_boot_ssrnat_leq_sub2lE_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.leq_sub2lE in exact t). Proof. meson [@mathcomp.boot.ssrnat.leq_subCl; @mathcomp.boot.ssrnat.subKn]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.leq_sub2lE lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_leq_sub2lE_lemmas.
Lemma mathcomp_boot_ssrnat_ltn_sub2lE_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.ltn_sub2lE in exact t). Proof. meson [@mathcomp.boot.ssrnat.ltn_subCr; @mathcomp.boot.ssrnat.subKn]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.ltn_sub2lE lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_ltn_sub2lE_lemmas.
Lemma mathcomp_boot_ssrnat_maxn0_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.maxn0 in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.maxn0 alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_maxn0_alone.
Lemma mathcomp_boot_ssrnat_maxnA_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.maxnA in exact t). Proof. meson [@mathcomp.boot.ssrnat.maxnAC; @mathcomp.boot.ssrnat.maxnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.maxnA lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_maxnA_lemmas.
Lemma mathcomp_boot_ssrnat_maxnCA_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.maxnCA in exact t). Proof. meson [@mathcomp.boot.ssrnat.maxnA; @mathcomp.boot.ssrnat.maxnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.maxnCA lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_maxnCA_lemmas.
Lemma mathcomp_boot_ssrnat_maxnACA_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.maxnACA in exact t). Proof. meson [@mathcomp.boot.ssrnat.maxnA; @mathcomp.boot.ssrnat.maxnCA]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.maxnACA lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_maxnACA_lemmas.
Lemma mathcomp_boot_ssrnat_maxnn_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.maxnn in exact t). Proof. meson [@mathcomp.boot.ssrnat.leqnn; @mathcomp.boot.ssrnat.maxn_idPl]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.maxnn lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_maxnn_lemmas.
Lemma mathcomp_boot_ssrnat_leq_maxr_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.leq_maxr in exact t). Proof. meson [@Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.ssrnat.leq_maxl; @mathcomp.boot.ssrnat.maxnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.leq_maxr lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_leq_maxr_lemmas.
Lemma mathcomp_boot_ssrnat_geq_max_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.geq_max in exact t). Proof. meson [@mathcomp.boot.ssrnat.gtn_max; @mathcomp.boot.ssrnat.ltnS]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.geq_max lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_geq_max_lemmas.
Lemma mathcomp_boot_ssrnat_minn0_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.minn0 in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.minn0 alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_minn0_alone.
Lemma mathcomp_boot_ssrnat_minnA_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.minnA in exact t). Proof. meson [@mathcomp.boot.ssrnat.minnAC; @mathcomp.boot.ssrnat.minnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.minnA lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_minnA_lemmas.
Lemma mathcomp_boot_ssrnat_minnCA_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.minnCA in exact t). Proof. meson [@mathcomp.boot.ssrnat.minnA; @mathcomp.boot.ssrnat.minnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.minnCA lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_minnCA_lemmas.
Lemma mathcomp_boot_ssrnat_minnACA_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.minnACA in exact t). Proof. meson [@mathcomp.boot.ssrnat.minnA; @mathcomp.boot.ssrnat.minnCA]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.minnACA lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_minnACA_lemmas.
Lemma mathcomp_boot_ssrnat_minnn_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.minnn in exact t). Proof. meson [@mathcomp.boot.ssrnat.leqnn; @mathcomp.boot.ssrnat.minn_idPl]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.minnn lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_minnn_lemmas.
Lemma mathcomp_boot_ssrnat_geq_min_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.geq_min in exact t). Proof. meson [@mathcomp.boot.ssrnat.gtn_min; @mathcomp.boot.ssrnat.ltnS]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.geq_min lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_geq_min_lemmas.
Lemma mathcomp_boot_ssrnat_ltn_min_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.ltn_min in exact t). Proof. meson [@mathcomp.boot.ssrnat.leq_min]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.ltn_min lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_ltn_min_lemmas.
Lemma mathcomp_boot_ssrnat_geq_minr_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.geq_minr in exact t). Proof. meson [@mathcomp.boot.ssrnat.geq_minl; @Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.ssrnat.minnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.geq_minr lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_geq_minr_lemmas.
Lemma mathcomp_boot_ssrnat_maxnK_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.maxnK in exact t). Proof. meson [@mathcomp.boot.ssrnat.leq_maxl; @mathcomp.boot.ssrnat.minn_idPr]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.maxnK lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_maxnK_lemmas.
Lemma mathcomp_boot_ssrnat_maxKn_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.maxKn in exact t). Proof. meson [@mathcomp.boot.ssrnat.leq_maxr; @mathcomp.boot.ssrnat.minn_idPl]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.maxKn lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_maxKn_lemmas.
Lemma mathcomp_boot_ssrnat_minnK_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.minnK in exact t). Proof. meson [@mathcomp.boot.ssrnat.geq_minl; @mathcomp.boot.ssrnat.maxn_idPr]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.minnK lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_minnK_lemmas.
Lemma mathcomp_boot_ssrnat_minKn_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.minKn in exact t). Proof. meson [@mathcomp.boot.ssrnat.geq_minr; @mathcomp.boot.ssrnat.maxn_idPl]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.minKn lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_minKn_lemmas.
Lemma mathcomp_boot_ssrnat_iterS_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.iterS in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.iterS alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_iterS_alone.
Lemma mathcomp_boot_ssrnat_iteriS_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.iteriS in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.iteriS alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_iteriS_alone.
Lemma mathcomp_boot_ssrnat_iter_succn_0_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.iter_succn_0 in exact t). Proof. meson [@mathcomp.boot.ssrnat.iter_succn]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.iter_succn_0 lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_iter_succn_0_lemmas.
Lemma mathcomp_boot_ssrnat_multE_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.multE in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.multE alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_multE_alone.
Lemma mathcomp_boot_ssrnat_mulnE_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.mulnE in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.mulnE alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_mulnE_alone.
Lemma mathcomp_boot_ssrnat_mul0n_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.mul0n in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.mul0n alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_mul0n_alone.
Lemma mathcomp_boot_ssrnat_mul1n_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.mul1n in exact t). Proof. meson [@mathcomp.boot.ssrnat.addn0]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.mul1n lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_mul1n_lemmas.
Lemma mathcomp_boot_ssrnat_mulSn_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.mulSn in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.mulSn alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_mulSn_alone.
Lemma mathcomp_boot_ssrnat_mulSnr_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.mulSnr in exact t). Proof. meson [@mathcomp.boot.ssrnat.addnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.mulSnr lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_mulSnr_lemmas.
Lemma mathcomp_boot_ssrnat_mulnSr_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.mulnSr in exact t). Proof. meson [@mathcomp.boot.ssrnat.addnC; @mathcomp.boot.ssrnat.mulnS]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.mulnSr lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_mulnSr_lemmas.
Lemma mathcomp_boot_ssrnat_iter_addn_0_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.iter_addn_0 in exact t). Proof. meson [@mathcomp.boot.ssrnat.addn0; @mathcomp.boot.ssrnat.iter_addn]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.iter_addn_0 lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_iter_addn_0_lemmas.
Lemma mathcomp_boot_ssrnat_mulnCA_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.mulnCA in exact t). Proof. meson [@mathcomp.boot.ssrnat.mulnA; @mathcomp.boot.ssrnat.mulnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.mulnCA lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_mulnCA_lemmas.
Lemma mathcomp_boot_ssrnat_mulnAC_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.mulnAC in exact t). Proof. meson [@mathcomp.boot.ssrnat.mulnA; @mathcomp.boot.ssrnat.mulnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.mulnAC lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_mulnAC_lemmas.
Lemma mathcomp_boot_ssrnat_mulnACA_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.mulnACA in exact t). Proof. meson [@mathcomp.boot.ssrnat.mulnA; @mathcomp.boot.ssrnat.mulnCA]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.mulnACA lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_mulnACA_lemmas.
Lemma mathcomp_boot_ssrnat_leq_pmulr_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.leq_pmulr in exact t). Proof. meson [@mathcomp.boot.ssrnat.leq_pmull; @mathcomp.boot.ssrnat.mulnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.leq_pmulr lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_leq_pmulr_lemmas.
Lemma mathcomp_boot_ssrnat_expnE_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.expnE in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.expnE alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_expnE_alone.
Lemma mathcomp_boot_ssrnat_expn0_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.expn0 in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.expn0 alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_expn0_alone.
Lemma mathcomp_boot_ssrnat_expn1_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.expn1 in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.expn1 alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_expn1_alone.
Lemma mathcomp_boot_ssrnat_expnSr_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.expnSr in exact t). Proof. meson [@mathcomp.boot.ssrnat.expnS; @mathcomp.boot.ssrnat.mulnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.expnSr lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_expnSr_lemmas.
Lemma mathcomp_boot_ssrnat_iter_muln_1_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.iter_muln_1 in exact t). Proof. meson [@mathcomp.boot.ssrnat.iter_muln; @mathcomp.boot.ssrnat.muln1]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.iter_muln_1 lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_iter_muln_1_lemmas.
Lemma mathcomp_boot_ssrnat_expnAC_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.expnAC in exact t). Proof. meson [@mathcomp.boot.ssrnat.expnM; @mathcomp.boot.ssrnat.mulnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.expnAC lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_expnAC_lemmas.
Lemma mathcomp_boot_ssrnat_fact0_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.fact0 in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.fact0 alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_fact0_alone.
Lemma mathcomp_boot_ssrnat_factS_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.factS in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.factS alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_factS_alone.
Lemma mathcomp_boot_ssrnat_mulnbr_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.mulnbr in exact t). Proof. meson [@mathcomp.boot.ssrnat.mulnC; @mathcomp.boot.ssrnat.mulnbl]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.mulnbr lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_mulnbr_lemmas.
Lemma mathcomp_boot_ssrnat_oddS_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.oddS in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.oddS alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_oddS_alone.
Lemma mathcomp_boot_ssrnat_double0_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.double0 in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.double0 alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_double0_alone.
Lemma mathcomp_boot_ssrnat_doubleS_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.doubleS in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.doubleS alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_doubleS_alone.
Lemma mathcomp_boot_ssrnat_muln2_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.muln2 in exact t). Proof. meson [@mathcomp.boot.ssrnat.mul2n; @mathcomp.boot.ssrnat.mulnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.muln2 lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_muln2_lemmas.
Lemma mathcomp_boot_ssrnat_ltn_Sdouble_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.ltn_Sdouble in exact t). Proof. meson [@mathcomp.boot.ssrnat.doubleS; @mathcomp.boot.ssrnat.leq_double]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.ltn_Sdouble lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_ltn_Sdouble_lemmas.
Lemma mathcomp_boot_ssrnat_odd_double_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.odd_double in exact t). Proof. meson [@Corelib.ssr.ssrbool.addbb; @mathcomp.boot.ssrnat.addnn; @mathcomp.boot.ssrnat.oddD]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.odd_double lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_odd_double_lemmas.
Lemma mathcomp_boot_ssrnat_doubleMl_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.doubleMl in exact t). Proof. meson [@mathcomp.boot.ssrnat.mul2n; @mathcomp.boot.ssrnat.mulnA]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.doubleMl lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_doubleMl_lemmas.
Lemma mathcomp_boot_ssrnat_doubleMr_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.doubleMr in exact t). Proof. meson [@mathcomp.boot.ssrnat.muln2; @mathcomp.boot.ssrnat.mulnA]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.doubleMr lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_doubleMr_lemmas.
Lemma mathcomp_boot_ssrnat_uphalfE_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.uphalfE in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.uphalfE alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_uphalfE_alone.
Lemma mathcomp_boot_ssrnat_half_double_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.half_double in exact t). Proof. meson [@mathcomp.boot.ssrnat.doubleK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.half_double lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_half_double_lemmas.
Lemma mathcomp_boot_ssrnat_double_inj_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.double_inj in exact t). Proof. meson [@Corelib.ssr.ssrfun.can_inj; @mathcomp.boot.ssrnat.doubleK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.double_inj lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_double_inj_lemmas.
Lemma mathcomp_boot_ssrnat_leq_half_double_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.leq_half_double in exact t). Proof. meson [@mathcomp.boot.ssrnat.ltnS; @mathcomp.boot.ssrnat.ltn_half_double]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.leq_half_double lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_leq_half_double_lemmas.
Lemma mathcomp_boot_ssrnat_geq_uphalf_double_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.geq_uphalf_double in exact t). Proof. meson [@mathcomp.boot.ssrnat.geq_half_double; @mathcomp.boot.ssrnat.uphalfE]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.geq_uphalf_double lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_geq_uphalf_double_lemmas.
Lemma mathcomp_boot_ssrnat_ltn_uphalf_double_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.ltn_uphalf_double in exact t). Proof. meson [@mathcomp.boot.ssrnat.ltn_half_double; @mathcomp.boot.ssrnat.uphalfE]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.ltn_uphalf_double lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_ltn_uphalf_double_lemmas.
Lemma mathcomp_boot_ssrnat_odd_gt2_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.odd_gt2 in exact t). Proof. meson [@mathcomp.boot.ssrnat.odd_geq]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.odd_gt2 lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_odd_gt2_lemmas.
Lemma mathcomp_boot_ssrnat_mulnn_alone : ltac:(let t := type of @mathcomp.boot.ssrnat.mulnn in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.mulnn alone". Abort.
Print Assumptions mathcomp_boot_ssrnat_mulnn_alone.
Lemma mathcomp_boot_ssrnat_mulnn_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.mulnn in exact t). Proof. meson [@mathcomp.boot.ssrnat.expnS; @mathcomp.boot.ssrnat.muln1]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.mulnn lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_mulnn_lemmas.
Lemma mathcomp_boot_ssrnat_ltn_sqr_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.ltn_sqr in exact t). Proof. meson [@mathcomp.boot.ssrnat.leqnSn; @mathcomp.boot.ssrnat.ltn_exp2r]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.ltn_sqr lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_ltn_sqr_lemmas.
Lemma mathcomp_boot_ssrnat_leq_sqr_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.leq_sqr in exact t). Proof. meson [@mathcomp.boot.ssrnat.leq_exp2r; @mathcomp.boot.ssrnat.leqnSn]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.leq_sqr lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_leq_sqr_lemmas.
Lemma mathcomp_boot_ssrnat_sqrn_gt0_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.sqrn_gt0 in exact t). Proof. meson [@mathcomp.boot.ssrnat.ltn_sqr]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.sqrn_gt0 lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_sqrn_gt0_lemmas.
Lemma mathcomp_boot_ssrnat_eqn_sqr_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.eqn_sqr in exact t). Proof. meson [@mathcomp.boot.ssrnat.eqn_exp2r; @mathcomp.boot.ssrnat.leqnSn]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.eqn_sqr lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_eqn_sqr_lemmas.
Lemma mathcomp_boot_ssrnat_sqrn_inj_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.sqrn_inj in exact t). Proof. meson [@mathcomp.boot.ssrnat.expIn; @mathcomp.boot.ssrnat.leqnSn]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.sqrn_inj lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_sqrn_inj_lemmas.
Lemma mathcomp_boot_ssrnat_ltnNleqif_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.ltnNleqif in exact t). Proof. meson [@mathcomp.boot.ssrnat.ltn_leqif; @Corelib.ssr.ssrbool.negbK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.ltnNleqif lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_ltnNleqif_lemmas.
Lemma mathcomp_boot_ssrnat_gtn_neqAge_subproof_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.gtn_neqAge_subproof in exact t). Proof. meson [@mathcomp.boot.eqtype.eq_sym; @mathcomp.boot.ssrnat.ltn_neqAle]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.gtn_neqAge_subproof lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_gtn_neqAge_subproof_lemmas.
Lemma mathcomp_boot_ssrnat_anti_geq_subproof_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.anti_geq_subproof in exact t). Proof. meson [@Corelib.ssr.ssrbool.andbC; @mathcomp.boot.ssrnat.anti_leq]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.anti_geq_subproof lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_anti_geq_subproof_lemmas.
Lemma mathcomp_boot_ssrnat_ltnW_homo_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.ltnW_homo in exact t). Proof. meson [@mathcomp.boot.eqtype.homoW; @mathcomp.boot.ssrnat.leqnn; @mathcomp.boot.ssrnat.ltn_neqAle]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.ltnW_homo lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_ltnW_homo_lemmas.
Lemma mathcomp_boot_ssrnat_incn_inj_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.incn_inj in exact t). Proof. meson [@mathcomp.boot.ssrnat.anti_leq; @mathcomp.boot.ssrnat.leqnn; @mathcomp.boot.eqtype.mono_inj]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.incn_inj lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_incn_inj_lemmas.
Lemma mathcomp_boot_ssrnat_decn_inj_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.decn_inj in exact t). Proof. meson [@mathcomp.boot.ssrnat.anti_geq_subproof; @mathcomp.boot.ssrnat.anti_leq; @mathcomp.boot.ssrnat.leqnn; @mathcomp.boot.eqtype.mono_inj]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.decn_inj lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_decn_inj_lemmas.
Lemma mathcomp_boot_ssrnat_ltn_pfact_lemmas : ltac:(let t := type of @mathcomp.boot.ssrnat.ltn_pfact in exact t). Proof. meson [@Corelib.ssr.ssrbool.inPhantom; @mathcomp.boot.ssrnat.leqW_mono_in; @mathcomp.boot.ssrnat.leq_pfact]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrnat.ltn_pfact lemmas". Abort.
Print Assumptions mathcomp_boot_ssrnat_ltn_pfact_lemmas.
