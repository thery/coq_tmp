From Meson Require Import MesonFO.
From mathcomp Require Import all_boot.
Lemma mathcomp_boot_monoid_expgnE_alone : ltac:(let t := type of @mathcomp.boot.monoid.expgnE in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.expgnE alone". Abort.
Print Assumptions mathcomp_boot_monoid_expgnE_alone.
Lemma mathcomp_boot_monoid_expg0_alone : ltac:(let t := type of @mathcomp.boot.monoid.expg0 in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.expg0 alone". Abort.
Print Assumptions mathcomp_boot_monoid_expg0_alone.
Lemma mathcomp_boot_monoid_expg1_alone : ltac:(let t := type of @mathcomp.boot.monoid.expg1 in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.expg1 alone". Abort.
Print Assumptions mathcomp_boot_monoid_expg1_alone.
Lemma mathcomp_boot_monoid_expg2_alone : ltac:(let t := type of @mathcomp.boot.monoid.expg2 in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.expg2 alone". Abort.
Print Assumptions mathcomp_boot_monoid_expg2_alone.
Lemma mathcomp_boot_monoid_expgSS_alone : ltac:(let t := type of @mathcomp.boot.monoid.expgSS in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.expgSS alone". Abort.
Print Assumptions mathcomp_boot_monoid_expgSS_alone.
Lemma mathcomp_boot_monoid_expgSr_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.expgSr in exact t). Proof. meson [@mathcomp.boot.ssrnat.addn1; @mathcomp.boot.monoid.expg1; @mathcomp.boot.monoid.expgnDr]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.expgSr lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_expgSr_lemmas.
Lemma mathcomp_boot_monoid_expgnAC_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.expgnAC in exact t). Proof. meson [@mathcomp.boot.monoid.expgnA; @mathcomp.boot.ssrnat.mulnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.expgnAC lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_expgnAC_lemmas.
Lemma mathcomp_boot_monoid_commuteX2_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.commuteX2 in exact t). Proof. meson [@mathcomp.boot.monoid.commuteX; @mathcomp.boot.monoid.commute_sym]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.commuteX2 lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_commuteX2_lemmas.
Lemma mathcomp_boot_monoid_eqg_invLR_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.eqg_invLR in exact t). Proof. meson [@mathcomp.boot.eqtype.inv_eq; @mathcomp.boot.monoid.invgK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.eqg_invLR lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_eqg_invLR_lemmas.
Lemma mathcomp_boot_monoid_conjgE_alone : ltac:(let t := type of @mathcomp.boot.monoid.conjgE in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.conjgE alone". Abort.
Print Assumptions mathcomp_boot_monoid_conjgE_alone.
Lemma mathcomp_boot_monoid_commgEl_alone : ltac:(let t := type of @mathcomp.boot.monoid.commgEl in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.commgEl alone". Abort.
Print Assumptions mathcomp_boot_monoid_commgEl_alone.
Lemma mathcomp_boot_monoid_divgg_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.divgg in exact t). Proof. meson [@mathcomp.boot.monoid.mulgV]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.divgg lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_divgg_lemmas.
Lemma mathcomp_boot_monoid_divgK_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.divgK in exact t). Proof. meson [@mathcomp.boot.monoid.mulgVK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.divgK lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_divgK_lemmas.
Lemma mathcomp_boot_monoid_mulgI_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.mulgI in exact t). Proof. meson [@Corelib.ssr.ssrfun.can_inj; @mathcomp.boot.monoid.mulKg]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.mulgI lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_mulgI_lemmas.
Lemma mathcomp_boot_monoid_mulIg_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.mulIg in exact t). Proof. meson [@Corelib.ssr.ssrfun.can_inj; @mathcomp.boot.monoid.mulgK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.mulIg lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_mulIg_lemmas.
Lemma mathcomp_boot_monoid_divgI_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.divgI in exact t). Proof. meson [@mathcomp.boot.monoid.invg_inj; @mathcomp.boot.monoid.mulgI]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.divgI lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_divgI_lemmas.
Lemma mathcomp_boot_monoid_divIg_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.divIg in exact t). Proof. meson [@mathcomp.boot.monoid.mulIg]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.divIg lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_divIg_lemmas.
Lemma mathcomp_boot_monoid_div1g_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.div1g in exact t). Proof. meson [@mathcomp.boot.monoid.mul1g]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.div1g lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_div1g_lemmas.
Lemma mathcomp_boot_monoid_divg1_eq_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.divg1_eq in exact t). Proof. meson [@mathcomp.boot.monoid.invg_inj; @mathcomp.boot.monoid.mulg1_eq]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.divg1_eq lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_divg1_eq_lemmas.
Lemma mathcomp_boot_monoid_mulg_eq1_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.mulg_eq1 in exact t). Proof. meson [@mathcomp.boot.monoid.divg_eq1; @mathcomp.boot.monoid.invgK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.mulg_eq1 lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_mulg_eq1_lemmas.
Lemma mathcomp_boot_monoid_conjgC_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.conjgC in exact t). Proof. meson [@mathcomp.boot.monoid.mulVKg]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.conjgC lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_conjgC_lemmas.
Lemma mathcomp_boot_monoid_conjg_inj_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.conjg_inj in exact t). Proof. meson [@Corelib.ssr.ssrfun.can_inj; @mathcomp.boot.monoid.conjgK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.conjg_inj lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_conjg_inj_lemmas.
Lemma mathcomp_boot_monoid_commg1_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.commg1 in exact t). Proof. meson [@mathcomp.boot.monoid.commgP; @mathcomp.boot.monoid.commute1; @mathcomp.boot.eqtype.eqP]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.commg1 lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_commg1_lemmas.
Lemma mathcomp_boot_monoid_commgg_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.commgg in exact t). Proof. meson [@mathcomp.boot.monoid.commgP; @mathcomp.boot.eqtype.eqP]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.commgg lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_commgg_lemmas.
Lemma mathcomp_boot_monoid_commgXg_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.commgXg in exact t). Proof. meson [@mathcomp.boot.monoid.commgP; @mathcomp.boot.monoid.commuteX; @mathcomp.boot.eqtype.eqP]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.commgXg lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_commgXg_lemmas.
Lemma mathcomp_boot_monoid_commgVg_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.commgVg in exact t). Proof. meson [@mathcomp.boot.monoid.commgP; @mathcomp.boot.monoid.commuteV; @mathcomp.boot.eqtype.eqP]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.commgVg lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_commgVg_lemmas.
Lemma mathcomp_boot_monoid_can2_gmulf1_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.can2_gmulf1 in exact t). Proof. meson [@Corelib.ssr.ssrfun.canLR; @mathcomp.boot.monoid.gmulf1]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.can2_gmulf1 lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_can2_gmulf1_lemmas.
Lemma mathcomp_boot_monoid_gmulf_prod_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.gmulf_prod in exact t). Proof. meson [@mathcomp.boot.bigop.big_morph; @mathcomp.boot.monoid.gmulf1; @mathcomp.boot.monoid.gmulfM]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.gmulf_prod lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_gmulf_prod_lemmas.
Lemma mathcomp_boot_monoid_idfun_gmulfM_alone : ltac:(let t := type of @mathcomp.boot.monoid.idfun_gmulfM in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.idfun_gmulfM alone". Abort.
Print Assumptions mathcomp_boot_monoid_idfun_gmulfM_alone.
Lemma mathcomp_boot_monoid_comp_gmulfM_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.comp_gmulfM in exact t). Proof. meson [@mathcomp.boot.monoid.gmulfM]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.comp_gmulfM lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_comp_gmulfM_lemmas.
Lemma mathcomp_boot_monoid_idfun_gmulf1_alone : ltac:(let t := type of @mathcomp.boot.monoid.idfun_gmulf1 in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.idfun_gmulf1 alone". Abort.
Print Assumptions mathcomp_boot_monoid_idfun_gmulf1_alone.
Lemma mathcomp_boot_monoid_one_fun_gmulfM_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.one_fun_gmulfM in exact t). Proof. meson [@mathcomp.boot.monoid.mulg1]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.one_fun_gmulfM lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_one_fun_gmulfM_lemmas.
Lemma mathcomp_boot_monoid_comp_gmulf1_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.comp_gmulf1 in exact t). Proof. meson [@mathcomp.boot.monoid.gmulf1]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.comp_gmulf1 lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_comp_gmulf1_lemmas.
Lemma mathcomp_boot_monoid_one_fun_gmulf1_alone : ltac:(let t := type of @mathcomp.boot.monoid.one_fun_gmulf1 in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.one_fun_gmulf1 alone". Abort.
Print Assumptions mathcomp_boot_monoid_one_fun_gmulf1_alone.
Lemma mathcomp_boot_monoid_gpredXNn_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.gpredXNn in exact t). Proof. meson [@mathcomp.boot.monoid.gpredVr; @mathcomp.boot.monoid.gpredXn; @Corelib.ssr.ssrbool.inPhantom]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.gpredXNn lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_gpredXNn_lemmas.
Lemma mathcomp_boot_monoid_gpredJ_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.gpredJ in exact t). Proof. meson [@mathcomp.boot.monoid.gpredM; @mathcomp.boot.monoid.gpredVr]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.gpredJ lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_gpredJ_lemmas.
Lemma mathcomp_boot_monoid_gpredR_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.gpredR in exact t). Proof. meson [@mathcomp.boot.monoid.gpredJ; @mathcomp.boot.monoid.gpredM; @mathcomp.boot.monoid.gpredVr]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.gpredR lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_gpredR_lemmas.
Lemma mathcomp_boot_monoid_valM_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.valM in exact t). Proof. meson [@mathcomp.boot.monoid.gmulfM]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.valM lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_valM_lemmas.
Lemma mathcomp_boot_monoid_Builders_110_valM_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.Builders_110.valM in exact t). Proof. meson [@mathcomp.boot.eqtype.SubK; @mathcomp.boot.monoid.gpredM; @HB.structures.id_phant; @mathcomp.boot.eqtype.valP]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.Builders_110.valM lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_Builders_110_valM_lemmas.
Lemma mathcomp_boot_monoid_val1_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.val1 in exact t). Proof. meson [@mathcomp.boot.monoid.gmulf1]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.val1 lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_val1_lemmas.
Lemma mathcomp_boot_monoid_Builders_129_val1_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.Builders_129.val1 in exact t). Proof. meson [@mathcomp.boot.eqtype.SubK; @HB.structures.id_phant; @Corelib.ssr.ssrfun.pair_of_and; @mathcomp.boot.monoid.SubChoice_isSubUMagma.umagma_closed_subproof]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.Builders_129.val1 lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_Builders_129_val1_lemmas.
Lemma mathcomp_boot_monoid_ffun_mulgA_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.ffun_mulgA in exact t). Proof. meson [@mathcomp.boot.finfun.ffunE; @mathcomp.boot.finfun.ffunP; @mathcomp.boot.monoid.mulgA]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.ffun_mulgA lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_ffun_mulgA_lemmas.
Lemma mathcomp_boot_monoid_ffun_mul1g_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.ffun_mul1g in exact t). Proof. meson [@mathcomp.boot.finfun.ffunE; @mathcomp.boot.finfun.ffunP; @mathcomp.boot.monoid.mul1g]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.ffun_mul1g lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_ffun_mul1g_lemmas.
Lemma mathcomp_boot_monoid_ffun_mulg1_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.ffun_mulg1 in exact t). Proof. meson [@mathcomp.boot.finfun.ffunE; @mathcomp.boot.finfun.ffunP; @mathcomp.boot.monoid.mulg1]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.ffun_mulg1 lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_ffun_mulg1_lemmas.
Lemma mathcomp_boot_monoid_ffun_mulVg_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.ffun_mulVg in exact t). Proof. meson [@mathcomp.boot.finfun.ffunE; @mathcomp.boot.finfun.ffunP; @mathcomp.boot.monoid.mulVg]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.ffun_mulVg lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_ffun_mulVg_lemmas.
Lemma mathcomp_boot_monoid_ffun_mulgV_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.ffun_mulgV in exact t). Proof. meson [@mathcomp.boot.finfun.ffunE; @mathcomp.boot.finfun.ffunP; @mathcomp.boot.monoid.mulgV]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.ffun_mulgV lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_ffun_mulgV_lemmas.
Lemma mathcomp_boot_monoid_fst_is_multiplicative_alone : ltac:(let t := type of @mathcomp.boot.monoid.fst_is_multiplicative in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.fst_is_multiplicative alone". Abort.
Print Assumptions mathcomp_boot_monoid_fst_is_multiplicative_alone.
Lemma mathcomp_boot_monoid_snd_is_multiplicative_alone : ltac:(let t := type of @mathcomp.boot.monoid.snd_is_multiplicative in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.snd_is_multiplicative alone". Abort.
Print Assumptions mathcomp_boot_monoid_snd_is_multiplicative_alone.
Lemma mathcomp_boot_monoid_pair_mulgA_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.pair_mulgA in exact t). Proof. meson [@mathcomp.boot.monoid.mulgA]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.pair_mulgA lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_pair_mulgA_lemmas.
Lemma mathcomp_boot_monoid_fst_is_umagma_morphism_alone : ltac:(let t := type of @mathcomp.boot.monoid.fst_is_umagma_morphism in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.fst_is_umagma_morphism alone". Abort.
Print Assumptions mathcomp_boot_monoid_fst_is_umagma_morphism_alone.
Lemma mathcomp_boot_monoid_snd_is_umagma_morphism_alone : ltac:(let t := type of @mathcomp.boot.monoid.snd_is_umagma_morphism in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.snd_is_umagma_morphism alone". Abort.
Print Assumptions mathcomp_boot_monoid_snd_is_umagma_morphism_alone.
Lemma mathcomp_boot_monoid_pair_mul1g_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.pair_mul1g in exact t). Proof. meson [@mathcomp.boot.monoid.mul1g]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.pair_mul1g lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_pair_mul1g_lemmas.
Lemma mathcomp_boot_monoid_pair_mulg1_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.pair_mulg1 in exact t). Proof. meson [@mathcomp.boot.monoid.mulg1]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.pair_mulg1 lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_pair_mulg1_lemmas.
Lemma mathcomp_boot_monoid_pair_mulVg_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.pair_mulVg in exact t). Proof. meson [@mathcomp.boot.monoid.mulVg]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.pair_mulVg lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_pair_mulVg_lemmas.
Lemma mathcomp_boot_monoid_pair_mulgV_lemmas : ltac:(let t := type of @mathcomp.boot.monoid.pair_mulgV in exact t). Proof. meson [@mathcomp.boot.monoid.mulgV]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.monoid.pair_mulgV lemmas". Abort.
Print Assumptions mathcomp_boot_monoid_pair_mulgV_lemmas.
