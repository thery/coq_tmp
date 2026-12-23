From Meson Require Import MesonFO.
From mathcomp Require Import all_boot.
Lemma Corelib_ssr_ssrfun_esym_alone : ltac:(let t := type of @Corelib.ssr.ssrfun.esym in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrfun.esym alone". Abort.
Print Assumptions Corelib_ssr_ssrfun_esym_alone.
Lemma Corelib_ssr_ssrfun_nesym_alone : ltac:(let t := type of @Corelib.ssr.ssrfun.nesym in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrfun.nesym alone". Abort.
Print Assumptions Corelib_ssr_ssrfun_nesym_alone.
Lemma Corelib_ssr_ssrfun_etrans_alone : ltac:(let t := type of @Corelib.ssr.ssrfun.etrans in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrfun.etrans alone". Abort.
Print Assumptions Corelib_ssr_ssrfun_etrans_alone.
Lemma Corelib_ssr_ssrfun_congr1_alone : ltac:(let t := type of @Corelib.ssr.ssrfun.congr1 in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrfun.congr1 alone". Abort.
Print Assumptions Corelib_ssr_ssrfun_congr1_alone.
Lemma Corelib_ssr_ssrfun_congr2_alone : ltac:(let t := type of @Corelib.ssr.ssrfun.congr2 in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrfun.congr2 alone". Abort.
Print Assumptions Corelib_ssr_ssrfun_congr2_alone.
Lemma Corelib_ssr_ssrfun_frefl_alone : ltac:(let t := type of @Corelib.ssr.ssrfun.frefl in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrfun.frefl alone". Abort.
Print Assumptions Corelib_ssr_ssrfun_frefl_alone.
Lemma Corelib_ssr_ssrfun_fsym_alone : ltac:(let t := type of @Corelib.ssr.ssrfun.fsym in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrfun.fsym alone". Abort.
Print Assumptions Corelib_ssr_ssrfun_fsym_alone.
Lemma Corelib_ssr_ssrfun_ftrans_alone : ltac:(let t := type of @Corelib.ssr.ssrfun.ftrans in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrfun.ftrans alone". Abort.
Print Assumptions Corelib_ssr_ssrfun_ftrans_alone.
Lemma Corelib_ssr_ssrfun_rrefl_alone : ltac:(let t := type of @Corelib.ssr.ssrfun.rrefl in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrfun.rrefl alone". Abort.
Print Assumptions Corelib_ssr_ssrfun_rrefl_alone.
Lemma Corelib_ssr_ssrfun_compA_alone : ltac:(let t := type of @Corelib.ssr.ssrfun.compA in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrfun.compA alone". Abort.
Print Assumptions Corelib_ssr_ssrfun_compA_alone.
Lemma Corelib_ssr_ssrfun_obindEapp_alone : ltac:(let t := type of @Corelib.ssr.ssrfun.obindEapp in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrfun.obindEapp alone". Abort.
Print Assumptions Corelib_ssr_ssrfun_obindEapp_alone.
Lemma Corelib_ssr_ssrfun_omapEbind_alone : ltac:(let t := type of @Corelib.ssr.ssrfun.omapEbind in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrfun.omapEbind alone". Abort.
Print Assumptions Corelib_ssr_ssrfun_omapEbind_alone.
Lemma Corelib_ssr_ssrfun_omapEapp_alone : ltac:(let t := type of @Corelib.ssr.ssrfun.omapEapp in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrfun.omapEapp alone". Abort.
Print Assumptions Corelib_ssr_ssrfun_omapEapp_alone.
Lemma Corelib_ssr_ssrfun_olift_comp_alone : ltac:(let t := type of @Corelib.ssr.ssrfun.olift_comp in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrfun.olift_comp alone". Abort.
Print Assumptions Corelib_ssr_ssrfun_olift_comp_alone.
Lemma Corelib_ssr_ssrfun_can_pcan_alone : ltac:(let t := type of @Corelib.ssr.ssrfun.can_pcan in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrfun.can_pcan alone". Abort.
Print Assumptions Corelib_ssr_ssrfun_can_pcan_alone.
Lemma Corelib_ssr_ssrfun_can_inj_alone : ltac:(let t := type of @Corelib.ssr.ssrfun.can_inj in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrfun.can_inj alone". Abort.
Print Assumptions Corelib_ssr_ssrfun_can_inj_alone.
Lemma Corelib_ssr_ssrfun_can_inj_lemmas : ltac:(let t := type of @Corelib.ssr.ssrfun.can_inj in exact t). Proof. meson [@Corelib.ssr.ssrfun.can_pcan; @Corelib.ssr.ssrfun.pcan_inj]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrfun.can_inj lemmas". Abort.
Print Assumptions Corelib_ssr_ssrfun_can_inj_lemmas.
Lemma Corelib_ssr_ssrfun_canLR_alone : ltac:(let t := type of @Corelib.ssr.ssrfun.canLR in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrfun.canLR alone". Abort.
Print Assumptions Corelib_ssr_ssrfun_canLR_alone.
Lemma Corelib_ssr_ssrfun_canRL_alone : ltac:(let t := type of @Corelib.ssr.ssrfun.canRL in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrfun.canRL alone". Abort.
Print Assumptions Corelib_ssr_ssrfun_canRL_alone.
Lemma Corelib_ssr_ssrfun_inj_id_alone : ltac:(let t := type of @Corelib.ssr.ssrfun.inj_id in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrfun.inj_id alone". Abort.
Print Assumptions Corelib_ssr_ssrfun_inj_id_alone.
Lemma Corelib_ssr_ssrfun_inj_can_sym_alone : ltac:(let t := type of @Corelib.ssr.ssrfun.inj_can_sym in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrfun.inj_can_sym alone". Abort.
Print Assumptions Corelib_ssr_ssrfun_inj_can_sym_alone.
Lemma Corelib_ssr_ssrfun_inj_comp_alone : ltac:(let t := type of @Corelib.ssr.ssrfun.inj_comp in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrfun.inj_comp alone". Abort.
Print Assumptions Corelib_ssr_ssrfun_inj_comp_alone.
Lemma Corelib_ssr_ssrfun_can_comp_alone : ltac:(let t := type of @Corelib.ssr.ssrfun.can_comp in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrfun.can_comp alone". Abort.
Print Assumptions Corelib_ssr_ssrfun_can_comp_alone.
Lemma Corelib_ssr_ssrfun_eq_can_alone : ltac:(let t := type of @Corelib.ssr.ssrfun.eq_can in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrfun.eq_can alone". Abort.
Print Assumptions Corelib_ssr_ssrfun_eq_can_alone.
Lemma Corelib_ssr_ssrfun_inj_can_eq_alone : ltac:(let t := type of @Corelib.ssr.ssrfun.inj_can_eq in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrfun.inj_can_eq alone". Abort.
Print Assumptions Corelib_ssr_ssrfun_inj_can_eq_alone.
Lemma Corelib_ssr_ssrfun_bij_can_eq_lemmas : ltac:(let t := type of @Corelib.ssr.ssrfun.bij_can_eq in exact t). Proof. meson [@Corelib.ssr.ssrfun.bij_can_sym; @Corelib.ssr.ssrfun.bij_inj; @Corelib.ssr.ssrfun.inj_can_eq]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrfun.bij_can_eq lemmas". Abort.
Print Assumptions Corelib_ssr_ssrfun_bij_can_eq_lemmas.
Lemma Corelib_ssr_ssrfun_inv_inj_alone : ltac:(let t := type of @Corelib.ssr.ssrfun.inv_inj in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrfun.inv_inj alone". Abort.
Print Assumptions Corelib_ssr_ssrfun_inv_inj_alone.
Lemma Corelib_ssr_ssrfun_inv_inj_lemmas : ltac:(let t := type of @Corelib.ssr.ssrfun.inv_inj in exact t). Proof. meson [@Corelib.ssr.ssrfun.can_inj]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrfun.inv_inj lemmas". Abort.
Print Assumptions Corelib_ssr_ssrfun_inv_inj_lemmas.
