From Meson Require Import MesonFO.
From mathcomp Require Import all_boot.
Lemma Corelib_ssr_ssrbool_is_true_true_l1 : ltac:(let t := type of @Corelib.ssr.ssrbool.is_true_true in exact t). Proof. meson. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.is_true_true l1". Abort.
Print Assumptions Corelib_ssr_ssrbool_is_true_true_l1.
Lemma Corelib_ssr_ssrbool_is_true_true_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.is_true_true in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.is_true_true alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_is_true_true_alone.
Lemma Corelib_ssr_ssrbool_not_false_is_true_l1 : ltac:(let t := type of @Corelib.ssr.ssrbool.not_false_is_true in exact t). Proof. meson. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.not_false_is_true l1". Abort.
Print Assumptions Corelib_ssr_ssrbool_not_false_is_true_l1.
Lemma Corelib_ssr_ssrbool_not_false_is_true_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.not_false_is_true in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.not_false_is_true alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_not_false_is_true_alone.
Lemma Corelib_ssr_ssrbool_isT_l1 : ltac:(let t := type of @Corelib.ssr.ssrbool.isT in exact t). Proof. meson. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.isT l1". Abort.
Print Assumptions Corelib_ssr_ssrbool_isT_l1.
Lemma Corelib_ssr_ssrbool_isT_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.isT in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.isT alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_isT_alone.
Lemma Corelib_ssr_ssrbool_isT_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.isT in exact t). Proof. meson [@Corelib.ssr.ssrbool.is_true_true]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.isT lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_isT_lemmas.
Lemma Corelib_ssr_ssrbool_notF_l1 : ltac:(let t := type of @Corelib.ssr.ssrbool.notF in exact t). Proof. meson. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.notF l1". Abort.
Print Assumptions Corelib_ssr_ssrbool_notF_l1.
Lemma Corelib_ssr_ssrbool_notF_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.notF in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.notF alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_notF_alone.
Lemma Corelib_ssr_ssrbool_notF_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.notF in exact t). Proof. meson [@Corelib.ssr.ssrbool.not_false_is_true]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.notF lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_notF_lemmas.
Lemma Corelib_ssr_ssrbool_negbNE_l1 : ltac:(let t := type of @Corelib.ssr.ssrbool.negbNE in exact t). Proof. meson. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.negbNE l1". Abort.
Print Assumptions Corelib_ssr_ssrbool_negbNE_l1.
Lemma Corelib_ssr_ssrbool_negbNE_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.negbNE in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.negbNE alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_negbNE_alone.
Lemma Corelib_ssr_ssrbool_negb_inj_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.negb_inj in exact t). Proof. meson [@Corelib.ssr.ssrfun.can_inj; @Corelib.ssr.ssrbool.negbK]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.negb_inj lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_negb_inj_lemmas.
Lemma Corelib_ssr_ssrbool_negbLR_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.negbLR in exact t). Proof. meson [@Corelib.ssr.ssrfun.canLR; @Corelib.ssr.ssrbool.negbK]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.negbLR lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_negbLR_lemmas.
Lemma Corelib_ssr_ssrbool_negbRL_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.negbRL in exact t). Proof. meson [@Corelib.ssr.ssrfun.canRL; @Corelib.ssr.ssrbool.negbK]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.negbRL lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_negbRL_lemmas.
Lemma Corelib_ssr_ssrbool_contra_l1 : ltac:(let t := type of @Corelib.ssr.ssrbool.contra in exact t). Proof. meson. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contra l1". Abort.
Print Assumptions Corelib_ssr_ssrbool_contra_l1.
Lemma Corelib_ssr_ssrbool_contra_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.contra in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contra alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_contra_alone.
Lemma Corelib_ssr_ssrbool_contraNN_l1 : ltac:(let t := type of @Corelib.ssr.ssrbool.contraNN in exact t). Proof. meson. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraNN l1". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraNN_l1.
Lemma Corelib_ssr_ssrbool_contraNN_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.contraNN in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraNN alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraNN_alone.
Lemma Corelib_ssr_ssrbool_contraNN_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.contraNN in exact t). Proof. meson [@Corelib.ssr.ssrbool.contra]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraNN lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraNN_lemmas.
Lemma Corelib_ssr_ssrbool_contraL_l1 : ltac:(let t := type of @Corelib.ssr.ssrbool.contraL in exact t). Proof. meson. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraL l1". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraL_l1.
Lemma Corelib_ssr_ssrbool_contraL_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.contraL in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraL alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraL_alone.
Lemma Corelib_ssr_ssrbool_contraTN_l1 : ltac:(let t := type of @Corelib.ssr.ssrbool.contraTN in exact t). Proof. meson. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraTN l1". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraTN_l1.
Lemma Corelib_ssr_ssrbool_contraTN_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.contraTN in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraTN alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraTN_alone.
Lemma Corelib_ssr_ssrbool_contraTN_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.contraTN in exact t). Proof. meson [@Corelib.ssr.ssrbool.contraL]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraTN lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraTN_lemmas.
Lemma Corelib_ssr_ssrbool_contraR_l1 : ltac:(let t := type of @Corelib.ssr.ssrbool.contraR in exact t). Proof. meson. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraR l1". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraR_l1.
Lemma Corelib_ssr_ssrbool_contraR_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.contraR in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraR alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraR_alone.
Lemma Corelib_ssr_ssrbool_contraNT_l1 : ltac:(let t := type of @Corelib.ssr.ssrbool.contraNT in exact t). Proof. meson. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraNT l1". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraNT_l1.
Lemma Corelib_ssr_ssrbool_contraNT_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.contraNT in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraNT alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraNT_alone.
Lemma Corelib_ssr_ssrbool_contraNT_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.contraNT in exact t). Proof. meson [@Corelib.ssr.ssrbool.contraR]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraNT lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraNT_lemmas.
Lemma Corelib_ssr_ssrbool_contraLR_l1 : ltac:(let t := type of @Corelib.ssr.ssrbool.contraLR in exact t). Proof. meson. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraLR l1". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraLR_l1.
Lemma Corelib_ssr_ssrbool_contraLR_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.contraLR in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraLR alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraLR_alone.
Lemma Corelib_ssr_ssrbool_contraTT_l1 : ltac:(let t := type of @Corelib.ssr.ssrbool.contraTT in exact t). Proof. meson. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraTT l1". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraTT_l1.
Lemma Corelib_ssr_ssrbool_contraTT_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.contraTT in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraTT alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraTT_alone.
Lemma Corelib_ssr_ssrbool_contraTT_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.contraTT in exact t). Proof. meson [@Corelib.ssr.ssrbool.contraLR]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraTT lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraTT_lemmas.
Lemma Corelib_ssr_ssrbool_contraT_l1 : ltac:(let t := type of @Corelib.ssr.ssrbool.contraT in exact t). Proof. meson. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraT l1". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraT_l1.
Lemma Corelib_ssr_ssrbool_contraT_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.contraT in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraT alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraT_alone.
Lemma Corelib_ssr_ssrbool_contraT_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.contraT in exact t). Proof. meson [@Corelib.ssr.ssrbool.is_true_true]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraT lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraT_lemmas.
Lemma Corelib_ssr_ssrbool_wlog_neg_l1 : ltac:(let t := type of @Corelib.ssr.ssrbool.wlog_neg in exact t). Proof. meson. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.wlog_neg l1". Abort.
Print Assumptions Corelib_ssr_ssrbool_wlog_neg_l1.
Lemma Corelib_ssr_ssrbool_wlog_neg_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.wlog_neg in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.wlog_neg alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_wlog_neg_alone.
Lemma Corelib_ssr_ssrbool_wlog_neg_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.wlog_neg in exact t). Proof. meson [@Corelib.ssr.ssrbool.is_true_true]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.wlog_neg lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_wlog_neg_lemmas.
Lemma Corelib_ssr_ssrbool_contraFT_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.contraFT in exact t). Proof. meson [@Corelib.ssr.ssrbool.contraR; @Corelib.ssr.ssrbool.negbT]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraFT lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraFT_lemmas.
Lemma Corelib_ssr_ssrbool_contraFN_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.contraFN in exact t). Proof. meson [@Corelib.ssr.ssrbool.contra; @Corelib.ssr.ssrbool.negbT]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraFN lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraFN_lemmas.
Lemma Corelib_ssr_ssrbool_contraTF_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.contraTF in exact t). Proof. meson [@Corelib.ssr.ssrbool.contraL; @Corelib.ssr.ssrbool.negbTE]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraTF lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraTF_lemmas.
Lemma Corelib_ssr_ssrbool_contraNF_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.contraNF in exact t). Proof. meson [@Corelib.ssr.ssrbool.contra; @Corelib.ssr.ssrbool.negbTE]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraNF lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraNF_lemmas.
Lemma Corelib_ssr_ssrbool_contraFF_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.contraFF in exact t). Proof. meson [@Corelib.ssr.ssrbool.contraFN; @Corelib.ssr.ssrbool.negbTE]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraFF lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraFF_lemmas.
Lemma Corelib_ssr_ssrbool_contra_not_l1 : ltac:(let t := type of @Corelib.ssr.ssrbool.contra_not in exact t). Proof. meson. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contra_not l1". Abort.
Print Assumptions Corelib_ssr_ssrbool_contra_not_l1.
Lemma Corelib_ssr_ssrbool_contra_not_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.contra_not in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contra_not alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_contra_not_alone.
Lemma Corelib_ssr_ssrbool_contraPnot_l1 : ltac:(let t := type of @Corelib.ssr.ssrbool.contraPnot in exact t). Proof. meson. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraPnot l1". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraPnot_l1.
Lemma Corelib_ssr_ssrbool_contraPnot_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.contraPnot in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraPnot alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraPnot_alone.
Lemma Corelib_ssr_ssrbool_contraTnot_l1 : ltac:(let t := type of @Corelib.ssr.ssrbool.contraTnot in exact t). Proof. meson. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraTnot l1". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraTnot_l1.
Lemma Corelib_ssr_ssrbool_contraTnot_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.contraTnot in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraTnot alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraTnot_alone.
Lemma Corelib_ssr_ssrbool_contraTnot_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.contraTnot in exact t). Proof. meson [@Corelib.ssr.ssrbool.not_false_is_true]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraTnot lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraTnot_lemmas.
Lemma Corelib_ssr_ssrbool_contraNnot_l1 : ltac:(let t := type of @Corelib.ssr.ssrbool.contraNnot in exact t). Proof. meson. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraNnot l1". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraNnot_l1.
Lemma Corelib_ssr_ssrbool_contraNnot_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.contraNnot in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraNnot alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraNnot_alone.
Lemma Corelib_ssr_ssrbool_contraNnot_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.contraNnot in exact t). Proof. meson [@Corelib.ssr.ssrbool.contraTnot; @Corelib.ssr.ssrbool.negbK]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraNnot lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraNnot_lemmas.
Lemma Corelib_ssr_ssrbool_contraPT_l1 : ltac:(let t := type of @Corelib.ssr.ssrbool.contraPT in exact t). Proof. meson. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraPT l1". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraPT_l1.
Lemma Corelib_ssr_ssrbool_contraPT_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.contraPT in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraPT alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraPT_alone.
Lemma Corelib_ssr_ssrbool_contraPT_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.contraPT in exact t). Proof. meson [@Corelib.ssr.ssrbool.isT; @Corelib.ssr.ssrbool.is_true_true]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraPT lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraPT_lemmas.
Lemma Corelib_ssr_ssrbool_contra_notT_l1 : ltac:(let t := type of @Corelib.ssr.ssrbool.contra_notT in exact t). Proof. meson. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contra_notT l1". Abort.
Print Assumptions Corelib_ssr_ssrbool_contra_notT_l1.
Lemma Corelib_ssr_ssrbool_contra_notT_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.contra_notT in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contra_notT alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_contra_notT_alone.
Lemma Corelib_ssr_ssrbool_contra_notT_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.contra_notT in exact t). Proof. meson [@Corelib.ssr.ssrbool.isT; @Corelib.ssr.ssrbool.is_true_true]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contra_notT lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_contra_notT_lemmas.
Lemma Corelib_ssr_ssrbool_contra_notN_l1 : ltac:(let t := type of @Corelib.ssr.ssrbool.contra_notN in exact t). Proof. meson. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contra_notN l1". Abort.
Print Assumptions Corelib_ssr_ssrbool_contra_notN_l1.
Lemma Corelib_ssr_ssrbool_contra_notN_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.contra_notN in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contra_notN alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_contra_notN_alone.
Lemma Corelib_ssr_ssrbool_contra_notN_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.contra_notN in exact t). Proof. meson [@Corelib.ssr.ssrbool.contra_notT; @Corelib.ssr.ssrbool.negbK]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contra_notN lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_contra_notN_lemmas.
Lemma Corelib_ssr_ssrbool_contraPN_l1 : ltac:(let t := type of @Corelib.ssr.ssrbool.contraPN in exact t). Proof. meson. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraPN l1". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraPN_l1.
Lemma Corelib_ssr_ssrbool_contraPN_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.contraPN in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraPN alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraPN_alone.
Lemma Corelib_ssr_ssrbool_contraPN_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.contraPN in exact t). Proof. meson [@Corelib.ssr.ssrbool.isT; @Corelib.ssr.ssrbool.is_true_true]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.contraPN lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_contraPN_lemmas.
Lemma Corelib_ssr_ssrbool_ifE_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.ifE in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.ifE alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_ifE_alone.
Lemma mathcomp_boot_ssrbool_relpre_trans_alone : ltac:(let t := type of @mathcomp.boot.ssrbool.relpre_trans in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.ssrbool.relpre_trans alone". Abort.
Print Assumptions mathcomp_boot_ssrbool_relpre_trans_alone.
Lemma Corelib_ssr_ssrbool_eqbLR_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.eqbLR in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.eqbLR alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_eqbLR_alone.
Lemma Corelib_ssr_ssrbool_eqbRL_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.eqbRL in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.eqbRL alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_eqbRL_alone.
Lemma Corelib_ssr_ssrbool_classicW_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.classicW in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.classicW alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_classicW_alone.
Lemma Corelib_ssr_ssrbool_classicW_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.classicW in exact t). Proof. meson [@Corelib.ssr.ssrbool.is_true_true]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.classicW lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_classicW_lemmas.
Lemma Corelib_ssr_ssrbool_classic_ex_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.classic_ex in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.classic_ex alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_classic_ex_alone.
Lemma Corelib_ssr_ssrbool_classic_ex_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.classic_ex in exact t). Proof. meson [@Corelib.ssr.ssrbool.classicP]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.classic_ex lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_classic_ex_lemmas.
Lemma Corelib_ssr_ssrbool_andTb_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.andTb in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.andTb alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_andTb_alone.
Lemma Corelib_ssr_ssrbool_andFb_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.andFb in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.andFb alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_andFb_alone.
Lemma Corelib_ssr_ssrbool_orTb_l1 : ltac:(let t := type of @Corelib.ssr.ssrbool.orTb in exact t). Proof. meson. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.orTb l1". Abort.
Print Assumptions Corelib_ssr_ssrbool_orTb_l1.
Lemma Corelib_ssr_ssrbool_orTb_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.orTb in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.orTb alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_orTb_alone.
Lemma Corelib_ssr_ssrbool_orTb_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.orTb in exact t). Proof. meson [@Corelib.ssr.ssrbool.is_true_true]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.orTb lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_orTb_lemmas.
Lemma Corelib_ssr_ssrbool_orFb_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.orFb in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.orFb alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_orFb_alone.
Lemma Corelib_ssr_ssrbool_orbT_l1 : ltac:(let t := type of @Corelib.ssr.ssrbool.orbT in exact t). Proof. meson. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.orbT l1". Abort.
Print Assumptions Corelib_ssr_ssrbool_orbT_l1.
Lemma Corelib_ssr_ssrbool_orbT_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.orbT in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.orbT alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_orbT_alone.
Lemma Corelib_ssr_ssrbool_orbT_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.orbT in exact t). Proof. meson [@Corelib.ssr.ssrbool.is_true_true]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.orbT lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_orbT_lemmas.
Lemma Corelib_ssr_ssrbool_implybT_l1 : ltac:(let t := type of @Corelib.ssr.ssrbool.implybT in exact t). Proof. meson. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.implybT l1". Abort.
Print Assumptions Corelib_ssr_ssrbool_implybT_l1.
Lemma Corelib_ssr_ssrbool_implybT_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.implybT in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.implybT alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_implybT_alone.
Lemma Corelib_ssr_ssrbool_implybT_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.implybT in exact t). Proof. meson [@Corelib.ssr.ssrbool.is_true_true]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.implybT lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_implybT_lemmas.
Lemma Corelib_ssr_ssrbool_implybF_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.implybF in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.implybF alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_implybF_alone.
Lemma Corelib_ssr_ssrbool_implyFb_l1 : ltac:(let t := type of @Corelib.ssr.ssrbool.implyFb in exact t). Proof. meson. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.implyFb l1". Abort.
Print Assumptions Corelib_ssr_ssrbool_implyFb_l1.
Lemma Corelib_ssr_ssrbool_implyFb_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.implyFb in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.implyFb alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_implyFb_alone.
Lemma Corelib_ssr_ssrbool_implyFb_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.implyFb in exact t). Proof. meson [@Corelib.ssr.ssrbool.is_true_true]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.implyFb lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_implyFb_lemmas.
Lemma Corelib_ssr_ssrbool_implyTb_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.implyTb in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.implyTb alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_implyTb_alone.
Lemma Corelib_ssr_ssrbool_implybb_l1 : ltac:(let t := type of @Corelib.ssr.ssrbool.implybb in exact t). Proof. meson. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.implybb l1". Abort.
Print Assumptions Corelib_ssr_ssrbool_implybb_l1.
Lemma Corelib_ssr_ssrbool_implybb_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.implybb in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.implybb alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_implybb_alone.
Lemma Corelib_ssr_ssrbool_implybb_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.implybb in exact t). Proof. meson [@Corelib.ssr.ssrbool.is_true_true]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.implybb lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_implybb_lemmas.
Lemma Corelib_ssr_ssrbool_addFb_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.addFb in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.addFb alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_addFb_alone.
Lemma Corelib_ssr_ssrbool_addTb_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.addTb in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.addTb alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_addTb_alone.
Lemma Corelib_ssr_ssrbool_sub_refl_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.sub_refl in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.sub_refl alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_sub_refl_alone.
Lemma Corelib_ssr_ssrbool_topredE_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.topredE in exact t). Proof. meson [@Corelib.ssr.ssrbool.mem_topred]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.topredE lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_topredE_lemmas.
Lemma Corelib_ssr_ssrbool_unfold_in_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.unfold_in in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.unfold_in alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_unfold_in_alone.
Lemma Corelib_ssr_ssrbool_simpl_predE_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.simpl_predE in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.simpl_predE alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_simpl_predE_alone.
Lemma Corelib_ssr_ssrbool_simpl_predE_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.simpl_predE in exact t). Proof. meson [@Corelib.ssr.ssrfun.frefl]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.simpl_predE lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_simpl_predE_lemmas.
Lemma Corelib_ssr_ssrbool_mem_simpl_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.mem_simpl in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.mem_simpl alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_mem_simpl_alone.
Lemma Corelib_ssr_ssrbool_memE_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.memE in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.memE alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_memE_alone.
Lemma Corelib_ssr_ssrbool_memE_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.memE in exact t). Proof. meson [@Corelib.ssr.ssrbool.mem_simpl]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.memE lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_memE_lemmas.
Lemma Corelib_ssr_ssrbool_qualifE_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.qualifE in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.qualifE alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_qualifE_alone.
Lemma Corelib_ssr_ssrbool_rev_trans_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.rev_trans in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.rev_trans alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_rev_trans_alone.
Lemma Corelib_ssr_ssrbool_forE_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.forE in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.forE alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_forE_alone.
Lemma Corelib_ssr_ssrbool_in1W_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.in1W in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.in1W alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_in1W_alone.
Lemma Corelib_ssr_ssrbool_in1W_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.in1W in exact t). Proof. meson [@Corelib.ssr.ssrbool.inPhantom]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.in1W lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_in1W_lemmas.
Lemma Corelib_ssr_ssrbool_in2W_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.in2W in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.in2W alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_in2W_alone.
Lemma Corelib_ssr_ssrbool_in2W_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.in2W in exact t). Proof. meson [@Corelib.ssr.ssrbool.inPhantom]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.in2W lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_in2W_lemmas.
Lemma Corelib_ssr_ssrbool_in3W_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.in3W in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.in3W alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_in3W_alone.
Lemma Corelib_ssr_ssrbool_in3W_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.in3W in exact t). Proof. meson [@Corelib.ssr.ssrbool.inPhantom]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.in3W lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_in3W_lemmas.
Lemma Corelib_ssr_ssrbool_sub_in1_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.sub_in1 in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.sub_in1 alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_sub_in1_alone.
Lemma Corelib_ssr_ssrbool_sub_in11_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.sub_in11 in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.sub_in11 alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_sub_in11_alone.
Lemma Corelib_ssr_ssrbool_sub_in111_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.sub_in111 in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.sub_in111 alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_sub_in111_alone.
Lemma Corelib_ssr_ssrbool_subon1_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.subon1 in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.subon1 alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_subon1_alone.
Lemma Corelib_ssr_ssrbool_subon1l_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.subon1l in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.subon1l alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_subon1l_alone.
Lemma Corelib_ssr_ssrbool_subon2_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.subon2 in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.subon2 alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_subon2_alone.
Lemma Corelib_ssr_ssrbool_canRL_in_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.canRL_in in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.canRL_in alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_canRL_in_alone.
Lemma Corelib_ssr_ssrbool_canRL_in_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.canRL_in in exact t). Proof. meson [@Corelib.ssr.ssrbool.inPhantom]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.canRL_in lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_canRL_in_lemmas.
Lemma Corelib_ssr_ssrbool_canRL_on_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.canRL_on in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.canRL_on alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_canRL_on_alone.
Lemma Corelib_ssr_ssrbool_canRL_on_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.canRL_on in exact t). Proof. meson [@Corelib.ssr.ssrbool.onPhantom]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.canRL_on lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_canRL_on_lemmas.
Lemma Corelib_ssr_ssrbool_on1W_in_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.on1W_in in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.on1W_in alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_on1W_in_alone.
Lemma Corelib_ssr_ssrbool_on1W_in_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.on1W_in in exact t). Proof. meson [@Corelib.ssr.ssrbool.inPhantom]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.on1W_in lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_on1W_in_lemmas.
Lemma Corelib_ssr_ssrbool_on1lW_in_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.on1lW_in in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.on1lW_in alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_on1lW_in_alone.
Lemma Corelib_ssr_ssrbool_on1lW_in_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.on1lW_in in exact t). Proof. meson [@Corelib.ssr.ssrbool.inPhantom; @Corelib.ssr.ssrbool.onPhantom]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.on1lW_in lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_on1lW_in_lemmas.
Lemma Corelib_ssr_ssrbool_on2W_in_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.on2W_in in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.on2W_in alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_on2W_in_alone.
Lemma Corelib_ssr_ssrbool_on2W_in_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.on2W_in in exact t). Proof. meson [@Corelib.ssr.ssrbool.inPhantom]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.on2W_in lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_on2W_in_lemmas.
Lemma Corelib_ssr_ssrbool_on1S_in_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.on1S_in in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.on1S_in alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_on1S_in_alone.
Lemma Corelib_ssr_ssrbool_on1S_in_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.on1S_in in exact t). Proof. meson [@Corelib.ssr.ssrbool.inPhantom]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.on1S_in lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_on1S_in_lemmas.
Lemma Corelib_ssr_ssrbool_on1lS_in_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.on1lS_in in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.on1lS_in alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_on1lS_in_alone.
Lemma Corelib_ssr_ssrbool_on1lS_in_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.on1lS_in in exact t). Proof. meson [@Corelib.ssr.ssrbool.inPhantom; @Corelib.ssr.ssrbool.onPhantom]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.on1lS_in lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_on1lS_in_lemmas.
Lemma Corelib_ssr_ssrbool_on2S_in_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.on2S_in in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.on2S_in alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_on2S_in_alone.
Lemma Corelib_ssr_ssrbool_on2S_in_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.on2S_in in exact t). Proof. meson [@Corelib.ssr.ssrbool.inPhantom]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.on2S_in lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_on2S_in_lemmas.
Lemma Corelib_ssr_ssrbool_can_in_pcan_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.can_in_pcan in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.can_in_pcan alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_can_in_pcan_alone.
Lemma Corelib_ssr_ssrbool_can_in_pcan_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.can_in_pcan in exact t). Proof. meson [@Corelib.ssr.ssrbool.inPhantom]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.can_in_pcan lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_can_in_pcan_lemmas.
Lemma Corelib_ssr_ssrbool_in_inj_comp_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.in_inj_comp in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.in_inj_comp alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_in_inj_comp_alone.
Lemma Corelib_ssr_ssrbool_in_inj_comp_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.in_inj_comp in exact t). Proof. meson [@Corelib.ssr.ssrbool.inPhantom]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.in_inj_comp lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_in_inj_comp_lemmas.
Lemma Corelib_ssr_ssrbool_sub_in2_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.sub_in2 in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.sub_in2 alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_sub_in2_alone.
Lemma Corelib_ssr_ssrbool_sub_in2_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.sub_in2 in exact t). Proof. meson [@Corelib.ssr.ssrbool.sub_in11]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.sub_in2 lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_sub_in2_lemmas.
Lemma Corelib_ssr_ssrbool_sub_in3_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.sub_in3 in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.sub_in3 alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_sub_in3_alone.
Lemma Corelib_ssr_ssrbool_sub_in3_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.sub_in3 in exact t). Proof. meson [@Corelib.ssr.ssrbool.sub_in111]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.sub_in3 lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_sub_in3_lemmas.
Lemma Corelib_ssr_ssrbool_sub_in12_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.sub_in12 in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.sub_in12 alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_sub_in12_alone.
Lemma Corelib_ssr_ssrbool_sub_in12_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.sub_in12 in exact t). Proof. meson [@Corelib.ssr.ssrbool.sub_in111]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.sub_in12 lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_sub_in12_lemmas.
Lemma Corelib_ssr_ssrbool_sub_in21_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.sub_in21 in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.sub_in21 alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_sub_in21_alone.
Lemma Corelib_ssr_ssrbool_sub_in21_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.sub_in21 in exact t). Proof. meson [@Corelib.ssr.ssrbool.sub_in111]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.sub_in21 lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_sub_in21_lemmas.
Lemma Corelib_ssr_ssrbool_monoW_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.monoW in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.monoW alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_monoW_alone.
Lemma Corelib_ssr_ssrbool_mono2W_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.mono2W in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.mono2W alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_mono2W_alone.
Lemma Corelib_ssr_ssrbool_homoRL_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.homoRL in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.homoRL alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_homoRL_alone.
Lemma Corelib_ssr_ssrbool_homoLR_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.homoLR in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.homoLR alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_homoLR_alone.
Lemma Corelib_ssr_ssrbool_monoLR_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.monoLR in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.monoLR alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_monoLR_alone.
Lemma Corelib_ssr_ssrbool_monoRL_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.monoRL in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.monoRL alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_monoRL_alone.
Lemma Corelib_ssr_ssrbool_homo_sym_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.homo_sym in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.homo_sym alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_homo_sym_alone.
Lemma Corelib_ssr_ssrbool_mono_sym_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.mono_sym in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.mono_sym alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_mono_sym_alone.
Lemma Corelib_ssr_ssrbool_homo_sym_in_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.homo_sym_in in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.homo_sym_in alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_homo_sym_in_alone.
Lemma Corelib_ssr_ssrbool_homo_sym_in_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.homo_sym_in in exact t). Proof. meson [@Corelib.ssr.ssrbool.inPhantom]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.homo_sym_in lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_homo_sym_in_lemmas.
Lemma Corelib_ssr_ssrbool_mono_sym_in_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.mono_sym_in in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.mono_sym_in alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_mono_sym_in_alone.
Lemma Corelib_ssr_ssrbool_mono_sym_in_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.mono_sym_in in exact t). Proof. meson [@Corelib.ssr.ssrbool.inPhantom]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.mono_sym_in lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_mono_sym_in_lemmas.
Lemma Corelib_ssr_ssrbool_homo_sym_in11_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.homo_sym_in11 in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.homo_sym_in11 alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_homo_sym_in11_alone.
Lemma Corelib_ssr_ssrbool_homo_sym_in11_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.homo_sym_in11 in exact t). Proof. meson [@Corelib.ssr.ssrbool.inPhantom]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.homo_sym_in11 lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_homo_sym_in11_lemmas.
Lemma Corelib_ssr_ssrbool_mono_sym_in11_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.mono_sym_in11 in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.mono_sym_in11 alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_mono_sym_in11_alone.
Lemma Corelib_ssr_ssrbool_mono_sym_in11_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.mono_sym_in11 in exact t). Proof. meson [@Corelib.ssr.ssrbool.inPhantom]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.mono_sym_in11 lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_mono_sym_in11_lemmas.
Lemma Corelib_ssr_ssrbool_onW_can_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.onW_can in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.onW_can alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_onW_can_alone.
Lemma Corelib_ssr_ssrbool_onW_can_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.onW_can in exact t). Proof. meson [@Corelib.ssr.ssrbool.onPhantom]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.onW_can lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_onW_can_lemmas.
Lemma Corelib_ssr_ssrbool_onW_can_in_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.onW_can_in in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.onW_can_in alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_onW_can_in_alone.
Lemma Corelib_ssr_ssrbool_onW_can_in_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.onW_can_in in exact t). Proof. meson [@Corelib.ssr.ssrbool.inPhantom; @Corelib.ssr.ssrbool.onPhantom]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.onW_can_in lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_onW_can_in_lemmas.
Lemma Corelib_ssr_ssrbool_in_onW_can_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.in_onW_can in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.in_onW_can alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_in_onW_can_alone.
Lemma Corelib_ssr_ssrbool_in_onW_can_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.in_onW_can in exact t). Proof. meson [@Corelib.ssr.ssrbool.inPhantom; @Corelib.ssr.ssrbool.onPhantom]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.in_onW_can lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_in_onW_can_lemmas.
Lemma Corelib_ssr_ssrbool_onS_can_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.onS_can in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.onS_can alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_onS_can_alone.
Lemma Corelib_ssr_ssrbool_onS_can_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.onS_can in exact t). Proof. meson [@Corelib.ssr.ssrbool.onPhantom]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.onS_can lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_onS_can_lemmas.
Lemma Corelib_ssr_ssrbool_onS_can_in_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.onS_can_in in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.onS_can_in alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_onS_can_in_alone.
Lemma Corelib_ssr_ssrbool_onS_can_in_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.onS_can_in in exact t). Proof. meson [@Corelib.ssr.ssrbool.inPhantom; @Corelib.ssr.ssrbool.onPhantom]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.onS_can_in lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_onS_can_in_lemmas.
Lemma Corelib_ssr_ssrbool_inj_can_sym_in_alone : ltac:(let t := type of @Corelib.ssr.ssrbool.inj_can_sym_in in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.inj_can_sym_in alone". Abort.
Print Assumptions Corelib_ssr_ssrbool_inj_can_sym_in_alone.
Lemma Corelib_ssr_ssrbool_inj_can_sym_in_lemmas : ltac:(let t := type of @Corelib.ssr.ssrbool.inj_can_sym_in in exact t). Proof. meson [@Corelib.ssr.ssrbool.inPhantom; @Corelib.ssr.ssrbool.is_true_true; @Corelib.ssr.ssrbool.onPhantom]. Qed.
Goal True. idtac "AXFOR Corelib.ssr.ssrbool.inj_can_sym_in lemmas". Abort.
Print Assumptions Corelib_ssr_ssrbool_inj_can_sym_in_lemmas.
