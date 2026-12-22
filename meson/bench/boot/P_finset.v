From Meson Require Import MesonFO.
From mathcomp Require Import all_boot.
Lemma mathcomp_boot_finset_in_set0_lemmas : ltac:(let t := type of @mathcomp.boot.finset.in_set0 in exact t). Proof. meson [@mathcomp.boot.finset.in_set]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.in_set0 lemmas". Abort.
Print Assumptions mathcomp_boot_finset_in_set0_lemmas.
Lemma mathcomp_boot_finset_set11_lemmas : ltac:(let t := type of @mathcomp.boot.finset.set11 in exact t). Proof. meson [@mathcomp.boot.eqtype.eq_refl; @mathcomp.boot.finset.in_set1]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.set11 lemmas". Abort.
Print Assumptions mathcomp_boot_finset_set11_lemmas.
Lemma mathcomp_boot_finset_set_nil_alone : ltac:(let t := type of @mathcomp.boot.finset.set_nil in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.set_nil alone". Abort.
Print Assumptions mathcomp_boot_finset_set_nil_alone.
Lemma mathcomp_boot_finset_set_nil_lemmas : ltac:(let t := type of @mathcomp.boot.finset.set_nil in exact t). Proof. meson [@mathcomp.boot.finset.enum_set0; @mathcomp.boot.finset.set_enum]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.set_nil lemmas". Abort.
Print Assumptions mathcomp_boot_finset_set_nil_lemmas.
Lemma mathcomp_boot_finset_in_setU_lemmas : ltac:(let t := type of @mathcomp.boot.finset.in_setU in exact t). Proof. meson [@mathcomp.boot.finset.in_set]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.in_setU lemmas". Abort.
Print Assumptions mathcomp_boot_finset_in_setU_lemmas.
Lemma mathcomp_boot_finset_setUSS_lemmas : ltac:(let t := type of @mathcomp.boot.finset.setUSS in exact t). Proof. meson [@mathcomp.boot.finset.setSU; @mathcomp.boot.finset.setUS; @mathcomp.boot.fintype.subset_trans]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.setUSS lemmas". Abort.
Print Assumptions mathcomp_boot_finset_setUSS_lemmas.
Lemma mathcomp_boot_finset_setU0_lemmas : ltac:(let t := type of @mathcomp.boot.finset.setU0 in exact t). Proof. meson [@mathcomp.boot.finset.set0U; @mathcomp.boot.finset.setUC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.setU0 lemmas". Abort.
Print Assumptions mathcomp_boot_finset_setU0_lemmas.
Lemma mathcomp_boot_finset_setUCA_lemmas : ltac:(let t := type of @mathcomp.boot.finset.setUCA in exact t). Proof. meson [@mathcomp.boot.finset.setUA; @mathcomp.boot.finset.setUC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.setUCA lemmas". Abort.
Print Assumptions mathcomp_boot_finset_setUCA_lemmas.
Lemma mathcomp_boot_finset_setUAC_lemmas : ltac:(let t := type of @mathcomp.boot.finset.setUAC in exact t). Proof. meson [@mathcomp.boot.finset.setUA; @mathcomp.boot.finset.setUC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.setUAC lemmas". Abort.
Print Assumptions mathcomp_boot_finset_setUAC_lemmas.
Lemma mathcomp_boot_finset_setUACA_lemmas : ltac:(let t := type of @mathcomp.boot.finset.setUACA in exact t). Proof. meson [@mathcomp.boot.finset.setUA; @mathcomp.boot.finset.setUCA]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.setUACA lemmas". Abort.
Print Assumptions mathcomp_boot_finset_setUACA_lemmas.
Lemma mathcomp_boot_finset_setUT_lemmas : ltac:(let t := type of @mathcomp.boot.finset.setUT in exact t). Proof. meson [@mathcomp.boot.finset.setTU; @mathcomp.boot.finset.setUC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.setUT lemmas". Abort.
Print Assumptions mathcomp_boot_finset_setUT_lemmas.
Lemma mathcomp_boot_finset_in_setI_lemmas : ltac:(let t := type of @mathcomp.boot.finset.in_setI in exact t). Proof. meson [@mathcomp.boot.finset.in_set]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.in_setI lemmas". Abort.
Print Assumptions mathcomp_boot_finset_in_setI_lemmas.
Lemma mathcomp_boot_finset_setISS_lemmas : ltac:(let t := type of @mathcomp.boot.finset.setISS in exact t). Proof. meson [@mathcomp.boot.finset.setIS; @mathcomp.boot.finset.setSI; @mathcomp.boot.fintype.subset_trans]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.setISS lemmas". Abort.
Print Assumptions mathcomp_boot_finset_setISS_lemmas.
Lemma mathcomp_boot_finset_setIT_lemmas : ltac:(let t := type of @mathcomp.boot.finset.setIT in exact t). Proof. meson [@mathcomp.boot.finset.setIC; @mathcomp.boot.finset.setTI]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.setIT lemmas". Abort.
Print Assumptions mathcomp_boot_finset_setIT_lemmas.
Lemma mathcomp_boot_finset_setI0_lemmas : ltac:(let t := type of @mathcomp.boot.finset.setI0 in exact t). Proof. meson [@mathcomp.boot.finset.set0I; @mathcomp.boot.finset.setIC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.setI0 lemmas". Abort.
Print Assumptions mathcomp_boot_finset_setI0_lemmas.
Lemma mathcomp_boot_finset_setICA_lemmas : ltac:(let t := type of @mathcomp.boot.finset.setICA in exact t). Proof. meson [@mathcomp.boot.finset.setIA; @mathcomp.boot.finset.setIC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.setICA lemmas". Abort.
Print Assumptions mathcomp_boot_finset_setICA_lemmas.
Lemma mathcomp_boot_finset_setIAC_lemmas : ltac:(let t := type of @mathcomp.boot.finset.setIAC in exact t). Proof. meson [@mathcomp.boot.finset.setIA; @mathcomp.boot.finset.setIC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.setIAC lemmas". Abort.
Print Assumptions mathcomp_boot_finset_setIAC_lemmas.
Lemma mathcomp_boot_finset_setIACA_lemmas : ltac:(let t := type of @mathcomp.boot.finset.setIACA in exact t). Proof. meson [@mathcomp.boot.finset.setIA; @mathcomp.boot.finset.setICA]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.setIACA lemmas". Abort.
Print Assumptions mathcomp_boot_finset_setIACA_lemmas.
Lemma mathcomp_boot_finset_in_setC_lemmas : ltac:(let t := type of @mathcomp.boot.finset.in_setC in exact t). Proof. meson [@mathcomp.boot.finset.in_set]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.in_setC lemmas". Abort.
Print Assumptions mathcomp_boot_finset_in_setC_lemmas.
Lemma mathcomp_boot_finset_setC_inj_lemmas : ltac:(let t := type of @mathcomp.boot.finset.setC_inj in exact t). Proof. meson [@Corelib.ssr.ssrfun.can_inj; @mathcomp.boot.finset.setCK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.setC_inj lemmas". Abort.
Print Assumptions mathcomp_boot_finset_setC_inj_lemmas.
Lemma mathcomp_boot_finset_setCT_lemmas : ltac:(let t := type of @mathcomp.boot.finset.setCT in exact t). Proof. meson [@mathcomp.boot.finset.setC0; @mathcomp.boot.finset.setCK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.setCT lemmas". Abort.
Print Assumptions mathcomp_boot_finset_setCT_lemmas.
Lemma mathcomp_boot_finset_in_setD_lemmas : ltac:(let t := type of @mathcomp.boot.finset.in_setD in exact t). Proof. meson [@mathcomp.boot.finset.in_set]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.in_setD lemmas". Abort.
Print Assumptions mathcomp_boot_finset_in_setD_lemmas.
Lemma mathcomp_boot_finset_setDSS_lemmas : ltac:(let t := type of @mathcomp.boot.finset.setDSS in exact t). Proof. meson [@mathcomp.boot.finset.setDS; @mathcomp.boot.finset.setSD; @mathcomp.boot.fintype.subset_trans]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.setDSS lemmas". Abort.
Print Assumptions mathcomp_boot_finset_setDSS_lemmas.
Lemma mathcomp_boot_finset_powersetE_lemmas : ltac:(let t := type of @mathcomp.boot.finset.powersetE in exact t). Proof. meson [@mathcomp.boot.finset.in_set]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.powersetE lemmas". Abort.
Print Assumptions mathcomp_boot_finset_powersetE_lemmas.
Lemma mathcomp_boot_finset_cardsE_lemmas : ltac:(let t := type of @mathcomp.boot.finset.cardsE in exact t). Proof. meson [@mathcomp.boot.fintype.eq_card; @mathcomp.boot.finset.in_set]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.cardsE lemmas". Abort.
Print Assumptions mathcomp_boot_finset_cardsE_lemmas.
Lemma mathcomp_boot_finset_card_gt0_lemmas : ltac:(let t := type of @mathcomp.boot.finset.card_gt0 in exact t). Proof. meson [@mathcomp.boot.finset.cards_eq0; @mathcomp.boot.ssrnat.lt0n]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.card_gt0 lemmas". Abort.
Print Assumptions mathcomp_boot_finset_card_gt0_lemmas.
Lemma mathcomp_boot_finset_cardsU_lemmas : ltac:(let t := type of @mathcomp.boot.finset.cardsU in exact t). Proof. meson [@mathcomp.boot.ssrnat.addnK; @mathcomp.boot.finset.cardsUI]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.cardsU lemmas". Abort.
Print Assumptions mathcomp_boot_finset_cardsU_lemmas.
Lemma mathcomp_boot_finset_cardsI_lemmas : ltac:(let t := type of @mathcomp.boot.finset.cardsI in exact t). Proof. meson [@mathcomp.boot.ssrnat.addKn; @mathcomp.boot.finset.cardsUI]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.cardsI lemmas". Abort.
Print Assumptions mathcomp_boot_finset_cardsI_lemmas.
Lemma mathcomp_boot_finset_cardsT_lemmas : ltac:(let t := type of @mathcomp.boot.finset.cardsT in exact t). Proof. meson [@mathcomp.boot.finset.cardsE]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.cardsT lemmas". Abort.
Print Assumptions mathcomp_boot_finset_cardsT_lemmas.
Lemma mathcomp_boot_finset_cardsD_lemmas : ltac:(let t := type of @mathcomp.boot.finset.cardsD in exact t). Proof. meson [@mathcomp.boot.ssrnat.addKn; @mathcomp.boot.finset.cardsID]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.cardsD lemmas". Abort.
Print Assumptions mathcomp_boot_finset_cardsD_lemmas.
Lemma mathcomp_boot_finset_cardsC_lemmas : ltac:(let t := type of @mathcomp.boot.finset.cardsC in exact t). Proof. meson [@mathcomp.boot.fintype.cardC; @mathcomp.boot.finset.cardsE]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.cardsC lemmas". Abort.
Print Assumptions mathcomp_boot_finset_cardsC_lemmas.
Lemma mathcomp_boot_finset_cardsCs_lemmas : ltac:(let t := type of @mathcomp.boot.finset.cardsCs in exact t). Proof. meson [@mathcomp.boot.ssrnat.addnK; @mathcomp.boot.finset.cardsC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.cardsCs lemmas". Abort.
Print Assumptions mathcomp_boot_finset_cardsCs_lemmas.
Lemma mathcomp_boot_finset_subsetU1_lemmas : ltac:(let t := type of @mathcomp.boot.finset.subsetU1 in exact t). Proof. meson [@mathcomp.boot.finset.subsetUr]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.subsetU1 lemmas". Abort.
Print Assumptions mathcomp_boot_finset_subsetU1_lemmas.
Lemma mathcomp_boot_finset_subD1set_lemmas : ltac:(let t := type of @mathcomp.boot.finset.subD1set in exact t). Proof. meson [@Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.finset.subsetDl]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.subD1set lemmas". Abort.
Print Assumptions mathcomp_boot_finset_subD1set_lemmas.
Lemma mathcomp_boot_finset_subsetC_lemmas : ltac:(let t := type of @mathcomp.boot.finset.subsetC in exact t). Proof. meson [@mathcomp.boot.finset.setCK; @mathcomp.boot.finset.setCS]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.subsetC lemmas". Abort.
Print Assumptions mathcomp_boot_finset_subsetC_lemmas.
Lemma mathcomp_boot_finset_subCset_lemmas : ltac:(let t := type of @mathcomp.boot.finset.subCset in exact t). Proof. meson [@mathcomp.boot.finset.setCK; @mathcomp.boot.finset.setCS]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.subCset lemmas". Abort.
Print Assumptions mathcomp_boot_finset_subCset_lemmas.
Lemma mathcomp_boot_finset_disjoints1_lemmas : ltac:(let t := type of @mathcomp.boot.finset.disjoints1 in exact t). Proof. meson [@mathcomp.boot.fintype.eq_disjoint1; @mathcomp.boot.finset.in_set1; @Corelib.ssr.ssrbool.in_simpl]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.disjoints1 lemmas". Abort.
Print Assumptions mathcomp_boot_finset_disjoints1_lemmas.
Lemma mathcomp_boot_finset_proper1set_lemmas : ltac:(let t := type of @mathcomp.boot.finset.proper1set in exact t). Proof. meson [@mathcomp.boot.fintype.proper_sub; @mathcomp.boot.finset.sub1set]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.proper1set lemmas". Abort.
Print Assumptions mathcomp_boot_finset_proper1set_lemmas.
Lemma mathcomp_boot_finset_properI_lemmas : ltac:(let t := type of @mathcomp.boot.finset.properI in exact t). Proof. meson [@Corelib.ssr.ssrbool.andP; @Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.fintype.proper_sub_trans; @mathcomp.boot.finset.subsetIl; @mathcomp.boot.finset.subsetIr]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.properI lemmas". Abort.
Print Assumptions mathcomp_boot_finset_properI_lemmas.
Lemma mathcomp_boot_finset_properU_lemmas : ltac:(let t := type of @mathcomp.boot.finset.properU in exact t). Proof. meson [@Corelib.ssr.ssrbool.andP; @Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.fintype.sub_proper_trans; @mathcomp.boot.finset.subsetUl; @mathcomp.boot.finset.subsetUr]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.properU lemmas". Abort.
Print Assumptions mathcomp_boot_finset_properU_lemmas.
Lemma mathcomp_boot_finset_properCr_lemmas : ltac:(let t := type of @mathcomp.boot.finset.properCr in exact t). Proof. meson [@mathcomp.boot.finset.properC; @mathcomp.boot.finset.setCK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.properCr lemmas". Abort.
Print Assumptions mathcomp_boot_finset_properCr_lemmas.
Lemma mathcomp_boot_finset_properCl_lemmas : ltac:(let t := type of @mathcomp.boot.finset.properCl in exact t). Proof. meson [@mathcomp.boot.finset.properC; @mathcomp.boot.finset.setCK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.properCl lemmas". Abort.
Print Assumptions mathcomp_boot_finset_properCl_lemmas.
Lemma mathcomp_boot_finset_has_set1_lemmas : ltac:(let t := type of @mathcomp.boot.finset.has_set1 in exact t). Proof. meson [@mathcomp.boot.finset.enum_set1; @mathcomp.boot.seq.has_seq1]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.has_set1 lemmas". Abort.
Print Assumptions mathcomp_boot_finset_has_set1_lemmas.
Lemma mathcomp_boot_finset_all_set1_lemmas : ltac:(let t := type of @mathcomp.boot.finset.all_set1 in exact t). Proof. meson [@mathcomp.boot.seq.all_seq1; @mathcomp.boot.finset.enum_set1]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.all_set1 lemmas". Abort.
Print Assumptions mathcomp_boot_finset_all_set1_lemmas.
Lemma mathcomp_boot_finset_in_setX_lemmas : ltac:(let t := type of @mathcomp.boot.finset.in_setX in exact t). Proof. meson [@mathcomp.boot.finset.in_set]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.in_setX lemmas". Abort.
Print Assumptions mathcomp_boot_finset_in_setX_lemmas.
Lemma mathcomp_boot_finset_in_setXn_lemmas : ltac:(let t := type of @mathcomp.boot.finset.in_setXn in exact t). Proof. meson [@mathcomp.boot.finset.in_set]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.in_setXn lemmas". Abort.
Print Assumptions mathcomp_boot_finset_in_setXn_lemmas.
Lemma mathcomp_boot_finset_imsetU1_lemmas : ltac:(let t := type of @mathcomp.boot.finset.imsetU1 in exact t). Proof. meson [@mathcomp.boot.finset.imsetU; @mathcomp.boot.finset.imset_set1]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.imsetU1 lemmas". Abort.
Print Assumptions mathcomp_boot_finset_imsetU1_lemmas.
Lemma mathcomp_boot_finset_imset2S_lemmas : ltac:(let t := type of @mathcomp.boot.finset.imset2S in exact t). Proof. meson [@mathcomp.boot.finset.imset2Sl; @mathcomp.boot.finset.imset2Sr; @Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.fintype.subset_trans]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.imset2S lemmas". Abort.
Print Assumptions mathcomp_boot_finset_imset2S_lemmas.
Lemma mathcomp_boot_finset_unset1N1_lemmas : ltac:(let t := type of @mathcomp.boot.finset.unset1N1 in exact t). Proof. meson [@Corelib.ssr.ssrbool.ifN]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.unset1N1 lemmas". Abort.
Print Assumptions mathcomp_boot_finset_unset1N1_lemmas.
Lemma mathcomp_boot_finset_big_set0_lemmas : ltac:(let t := type of @mathcomp.boot.finset.big_set0 in exact t). Proof. meson [@mathcomp.boot.bigop.big_pred0; @mathcomp.boot.finset.in_set]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.big_set0 lemmas". Abort.
Print Assumptions mathcomp_boot_finset_big_set0_lemmas.
Lemma mathcomp_boot_finset_big_set_lemmas : ltac:(let t := type of @mathcomp.boot.finset.big_set in exact t). Proof. meson [@mathcomp.boot.bigop.eq_bigl; @mathcomp.boot.finset.in_set]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.big_set lemmas". Abort.
Print Assumptions mathcomp_boot_finset_big_set_lemmas.
Lemma mathcomp_boot_finset_big_set1_lemmas : ltac:(let t := type of @mathcomp.boot.finset.big_set1 in exact t). Proof. meson [@mathcomp.boot.bigop.big_pred1; @mathcomp.boot.finset.in_set1; @Corelib.ssr.ssrbool.simpl_predE]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.big_set1 lemmas". Abort.
Print Assumptions mathcomp_boot_finset_big_set1_lemmas.
Lemma mathcomp_boot_finset_card_imset_lemmas : ltac:(let t := type of @mathcomp.boot.finset.card_imset in exact t). Proof. meson [@mathcomp.boot.fintype.card_image; @mathcomp.boot.finset.imset_card]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.card_imset lemmas". Abort.
Print Assumptions mathcomp_boot_finset_card_imset_lemmas.
Lemma mathcomp_boot_finset_can2_imset_pre_lemmas : ltac:(let t := type of @mathcomp.boot.finset.can2_imset_pre in exact t). Proof. meson [@mathcomp.boot.finset.can2_in_imset_pre; @Corelib.ssr.ssrbool.in1W]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.can2_imset_pre lemmas". Abort.
Print Assumptions mathcomp_boot_finset_can2_imset_pre_lemmas.
Lemma mathcomp_boot_finset_bigcup_max_lemmas : ltac:(let t := type of @mathcomp.boot.finset.bigcup_max in exact t). Proof. meson [@mathcomp.boot.finset.bigcup_sup; @mathcomp.boot.fintype.subset_trans]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.bigcup_max lemmas". Abort.
Print Assumptions mathcomp_boot_finset_bigcup_max_lemmas.
Lemma mathcomp_boot_finset_bigcap_min_lemmas : ltac:(let t := type of @mathcomp.boot.finset.bigcap_min in exact t). Proof. meson [@mathcomp.boot.finset.bigcap_inf; @mathcomp.boot.fintype.subset_trans]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.bigcap_min lemmas". Abort.
Print Assumptions mathcomp_boot_finset_bigcap_min_lemmas.
Lemma mathcomp_boot_finset_setC_bigcup_lemmas : ltac:(let t := type of @mathcomp.boot.finset.setC_bigcup in exact t). Proof. meson [@mathcomp.boot.bigop.big_morph; @mathcomp.boot.finset.setC0; @mathcomp.boot.finset.setCU]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.setC_bigcup lemmas". Abort.
Print Assumptions mathcomp_boot_finset_setC_bigcup_lemmas.
Lemma mathcomp_boot_finset_setC_bigcap_lemmas : ltac:(let t := type of @mathcomp.boot.finset.setC_bigcap in exact t). Proof. meson [@mathcomp.boot.bigop.big_morph; @mathcomp.boot.finset.setCI; @mathcomp.boot.finset.setCT]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.setC_bigcap lemmas". Abort.
Print Assumptions mathcomp_boot_finset_setC_bigcap_lemmas.
Lemma mathcomp_boot_finset_cover1_lemmas : ltac:(let t := type of @mathcomp.boot.finset.cover1 in exact t). Proof. meson [@mathcomp.boot.finset.big_set1]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.cover1 lemmas". Abort.
Print Assumptions mathcomp_boot_finset_cover1_lemmas.
Lemma mathcomp_boot_finset_trivIsetS_lemmas : ltac:(let t := type of @mathcomp.boot.finset.trivIsetS in exact t). Proof. meson [@Corelib.ssr.ssrbool.inPhantom; @Corelib.ssr.ssrbool.sub_in2; @mathcomp.boot.fintype.subsetP; @mathcomp.boot.finset.trivIsetP]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.trivIsetS lemmas". Abort.
Print Assumptions mathcomp_boot_finset_trivIsetS_lemmas.
Lemma mathcomp_boot_finset_transversal_reprK_lemmas : ltac:(let t := type of @mathcomp.boot.finset.transversal_reprK in exact t). Proof. meson [@mathcomp.boot.finset.def_pblock; @Corelib.ssr.ssrbool.inPhantom; @Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.finset.repr_mem_pblock; @mathcomp.boot.finset.tiP_subproof; @mathcomp.boot.finset.trX_subproof]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.transversal_reprK lemmas". Abort.
Print Assumptions mathcomp_boot_finset_transversal_reprK_lemmas.
Lemma mathcomp_boot_finset_pblock_inj_lemmas : ltac:(let t := type of @mathcomp.boot.finset.pblock_inj in exact t). Proof. meson [@Corelib.ssr.ssrbool.can_in_inj; @Corelib.ssr.ssrbool.inPhantom; @mathcomp.boot.finset.pblockK; @mathcomp.boot.finset.sXP_subproof; @mathcomp.boot.finset.tiP_subproof; @mathcomp.boot.finset.trX_subproof]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.pblock_inj lemmas". Abort.
Print Assumptions mathcomp_boot_finset_pblock_inj_lemmas.
Lemma mathcomp_boot_finset_minsetp_lemmas : ltac:(let t := type of @mathcomp.boot.finset.minsetp in exact t). Proof. meson [@mathcomp.boot.finset.minsetP]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.minsetp lemmas". Abort.
Print Assumptions mathcomp_boot_finset_minsetp_lemmas.
Lemma mathcomp_boot_finset_maxsetp_lemmas : ltac:(let t := type of @mathcomp.boot.finset.maxsetp in exact t). Proof. meson [@mathcomp.boot.finset.maxsetP]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.maxsetp lemmas". Abort.
Print Assumptions mathcomp_boot_finset_maxsetp_lemmas.
Lemma mathcomp_boot_finset_fixsetKn_lemmas : ltac:(let t := type of @mathcomp.boot.finset.fixsetKn in exact t). Proof. meson [@mathcomp.boot.finset.fixsetK; @mathcomp.boot.ssrnat.iter_fix]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.fixsetKn lemmas". Abort.
Print Assumptions mathcomp_boot_finset_fixsetKn_lemmas.
Lemma mathcomp_boot_finset_fix_order_proof_alone : ltac:(let t := type of @mathcomp.boot.finset.fix_order_proof in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.fix_order_proof alone". Abort.
Print Assumptions mathcomp_boot_finset_fix_order_proof_alone.
Lemma mathcomp_boot_finset_fix_order_eq0_lemmas : ltac:(let t := type of @mathcomp.boot.finset.fix_order_eq0 in exact t). Proof. meson [@mathcomp.boot.finset.fix_order_gt0; @mathcomp.boot.ssrnat.leqn0; @mathcomp.boot.ssrnat.ltnNge; @mathcomp.boot.ssrnat.ltnS]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.fix_order_eq0 lemmas". Abort.
Print Assumptions mathcomp_boot_finset_fix_order_eq0_lemmas.
Lemma mathcomp_boot_finset_le_fix_order_lemmas : ltac:(let t := type of @mathcomp.boot.finset.le_fix_order in exact t). Proof. meson [@mathcomp.boot.finset.fix_order_small]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.le_fix_order lemmas". Abort.
Print Assumptions mathcomp_boot_finset_le_fix_order_lemmas.
Lemma mathcomp_boot_finset_ftaggedE_lemmas : ltac:(let t := type of @mathcomp.boot.finset.ftaggedE in exact t). Proof. meson [@mathcomp.boot.finfun.etaggedE; @mathcomp.boot.finfun.tag_fprod_fun; @mathcomp.boot.eqtype.untagE]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finset.ftaggedE lemmas". Abort.
Print Assumptions mathcomp_boot_finset_ftaggedE_lemmas.
