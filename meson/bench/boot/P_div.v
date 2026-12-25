From Meson Require Import MesonFO.
From mathcomp Require Import all_boot.
Lemma mathcomp_boot_div_divn0_alone : ltac:(let t := type of @mathcomp.boot.div.divn0 in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.divn0 alone". Abort.
Print Assumptions mathcomp_boot_div_divn0_alone.
Lemma mathcomp_boot_div_modn0_alone : ltac:(let t := type of @mathcomp.boot.div.modn0 in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.modn0 alone". Abort.
Print Assumptions mathcomp_boot_div_modn0_alone.
Lemma mathcomp_boot_div_mulKn_lemmas : ltac:(let t := type of @mathcomp.boot.div.mulKn in exact t). Proof. meson [@mathcomp.boot.ssrnat.mulnC; @mathcomp.boot.div.mulnK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.mulKn lemmas". Abort.
Print Assumptions mathcomp_boot_div_mulKn_lemmas.
Lemma mathcomp_boot_div_ltn_pmod_lemmas : ltac:(let t := type of @mathcomp.boot.div.ltn_pmod in exact t). Proof. meson [@mathcomp.boot.div.ltn_mod]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.ltn_pmod lemmas". Abort.
Print Assumptions mathcomp_boot_div_ltn_pmod_lemmas.
Lemma mathcomp_boot_div_divnAC_lemmas : ltac:(let t := type of @mathcomp.boot.div.divnAC in exact t). Proof. meson [@mathcomp.boot.div.divnMA; @mathcomp.boot.ssrnat.mulnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.divnAC lemmas". Abort.
Print Assumptions mathcomp_boot_div_divnAC_lemmas.
Lemma mathcomp_boot_div_modnDl_lemmas : ltac:(let t := type of @mathcomp.boot.div.modnDl in exact t). Proof. meson [@mathcomp.boot.div.modnMDl; @mathcomp.boot.ssrnat.mul1n]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.modnDl lemmas". Abort.
Print Assumptions mathcomp_boot_div_modnDl_lemmas.
Lemma mathcomp_boot_div_modnDr_lemmas : ltac:(let t := type of @mathcomp.boot.div.modnDr in exact t). Proof. meson [@mathcomp.boot.ssrnat.addnC; @mathcomp.boot.div.modnDl]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.modnDr lemmas". Abort.
Print Assumptions mathcomp_boot_div_modnDr_lemmas.
Lemma mathcomp_boot_div_modnn_lemmas : ltac:(let t := type of @mathcomp.boot.div.modnn in exact t). Proof. meson [@mathcomp.boot.div.mod0n; @mathcomp.boot.div.modnDr]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.modnn lemmas". Abort.
Print Assumptions mathcomp_boot_div_modnn_lemmas.
Lemma mathcomp_boot_div_modnMr_lemmas : ltac:(let t := type of @mathcomp.boot.div.modnMr in exact t). Proof. meson [@mathcomp.boot.div.modnMl; @mathcomp.boot.ssrnat.mulnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.modnMr lemmas". Abort.
Print Assumptions mathcomp_boot_div_modnMr_lemmas.
Lemma mathcomp_boot_div_modnDm_lemmas : ltac:(let t := type of @mathcomp.boot.div.modnDm in exact t). Proof. meson [@mathcomp.boot.div.modnDml; @mathcomp.boot.div.modnDmr]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.modnDm lemmas". Abort.
Print Assumptions mathcomp_boot_div_modnDm_lemmas.
Lemma mathcomp_boot_div_modnMm_lemmas : ltac:(let t := type of @mathcomp.boot.div.modnMm in exact t). Proof. meson [@mathcomp.boot.div.modnMml; @mathcomp.boot.div.modnMmr]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.modnMm lemmas". Abort.
Print Assumptions mathcomp_boot_div_modnMm_lemmas.
Lemma mathcomp_boot_div_dvd0n_alone : ltac:(let t := type of @mathcomp.boot.div.dvd0n in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.dvd0n alone". Abort.
Print Assumptions mathcomp_boot_div_dvd0n_alone.
Lemma mathcomp_boot_div_dvdn_mulr_lemmas : ltac:(let t := type of @mathcomp.boot.div.dvdn_mulr in exact t). Proof. meson [@mathcomp.boot.div.dvdn_mull; @Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.ssrnat.mulnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.dvdn_mulr lemmas". Abort.
Print Assumptions mathcomp_boot_div_dvdn_mulr_lemmas.
Lemma mathcomp_boot_div_divnK_lemmas : ltac:(let t := type of @mathcomp.boot.div.divnK in exact t). Proof. meson [@mathcomp.boot.div.dvdn_eq; @mathcomp.boot.eqtype.eqP]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.divnK lemmas". Abort.
Print Assumptions mathcomp_boot_div_divnK_lemmas.
Lemma mathcomp_boot_div_dvdn_div_lemmas : ltac:(let t := type of @mathcomp.boot.div.dvdn_div in exact t). Proof. meson [@mathcomp.boot.div.divnK; @mathcomp.boot.div.dvdn_mulr; @mathcomp.boot.div.dvdnn]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.dvdn_div lemmas". Abort.
Print Assumptions mathcomp_boot_div_dvdn_div_lemmas.
Lemma mathcomp_boot_div_dvdn_addl_lemmas : ltac:(let t := type of @mathcomp.boot.div.dvdn_addl in exact t). Proof. meson [@mathcomp.boot.ssrnat.addnC; @mathcomp.boot.div.dvdn_addr]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.dvdn_addl lemmas". Abort.
Print Assumptions mathcomp_boot_div_dvdn_addl_lemmas.
Lemma mathcomp_boot_div_dvdn_add_lemmas : ltac:(let t := type of @mathcomp.boot.div.dvdn_add in exact t). Proof. meson [@mathcomp.boot.div.dvdn_addr]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.dvdn_add lemmas". Abort.
Print Assumptions mathcomp_boot_div_dvdn_add_lemmas.
Lemma mathcomp_boot_div_gcdn1_lemmas : ltac:(let t := type of @mathcomp.boot.div.gcdn1 in exact t). Proof. meson [@mathcomp.boot.div.gcd1n; @mathcomp.boot.div.gcdnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.gcdn1 lemmas". Abort.
Print Assumptions mathcomp_boot_div_gcdn1_lemmas.
Lemma mathcomp_boot_div_dvdn_gcdl_lemmas : ltac:(let t := type of @mathcomp.boot.div.dvdn_gcdl in exact t). Proof. meson [@mathcomp.boot.div.dvdn_gcdr; @mathcomp.boot.div.gcdnC; @Corelib.ssr.ssrbool.is_true_true]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.dvdn_gcdl lemmas". Abort.
Print Assumptions mathcomp_boot_div_dvdn_gcdl_lemmas.
Lemma mathcomp_boot_div_gcdnDl_lemmas : ltac:(let t := type of @mathcomp.boot.div.gcdnDl in exact t). Proof. meson [@mathcomp.boot.div.gcdnMDl; @mathcomp.boot.ssrnat.mul1n]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.gcdnDl lemmas". Abort.
Print Assumptions mathcomp_boot_div_gcdnDl_lemmas.
Lemma mathcomp_boot_div_gcdnDr_lemmas : ltac:(let t := type of @mathcomp.boot.div.gcdnDr in exact t). Proof. meson [@mathcomp.boot.ssrnat.addnC; @mathcomp.boot.div.gcdnDl]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.gcdnDr lemmas". Abort.
Print Assumptions mathcomp_boot_div_gcdnDr_lemmas.
Lemma mathcomp_boot_div_gcdnMr_lemmas : ltac:(let t := type of @mathcomp.boot.div.gcdnMr in exact t). Proof. meson [@mathcomp.boot.div.gcdnMl; @mathcomp.boot.ssrnat.mulnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.gcdnMr lemmas". Abort.
Print Assumptions mathcomp_boot_div_gcdnMr_lemmas.
Lemma mathcomp_boot_div_gcdn_modr_lemmas : ltac:(let t := type of @mathcomp.boot.div.gcdn_modr in exact t). Proof. meson [@mathcomp.boot.div.divn_eq; @mathcomp.boot.div.gcdnMDl]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.gcdn_modr lemmas". Abort.
Print Assumptions mathcomp_boot_div_gcdn_modr_lemmas.
Lemma mathcomp_boot_div_gcdn_modl_lemmas : ltac:(let t := type of @mathcomp.boot.div.gcdn_modl in exact t). Proof. meson [@mathcomp.boot.div.gcdnC; @mathcomp.boot.div.gcdn_modr]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.gcdn_modl lemmas". Abort.
Print Assumptions mathcomp_boot_div_gcdn_modl_lemmas.
Lemma mathcomp_boot_div_gcdnA_lemmas : ltac:(let t := type of @mathcomp.boot.div.gcdnA in exact t). Proof. meson [@mathcomp.boot.div.gcdnAC; @mathcomp.boot.div.gcdnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.gcdnA lemmas". Abort.
Print Assumptions mathcomp_boot_div_gcdnA_lemmas.
Lemma mathcomp_boot_div_gcdnCA_lemmas : ltac:(let t := type of @mathcomp.boot.div.gcdnCA in exact t). Proof. meson [@mathcomp.boot.div.gcdnA; @mathcomp.boot.div.gcdnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.gcdnCA lemmas". Abort.
Print Assumptions mathcomp_boot_div_gcdnCA_lemmas.
Lemma mathcomp_boot_div_gcdnACA_lemmas : ltac:(let t := type of @mathcomp.boot.div.gcdnACA in exact t). Proof. meson [@mathcomp.boot.div.gcdnA; @mathcomp.boot.div.gcdnCA]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.gcdnACA lemmas". Abort.
Print Assumptions mathcomp_boot_div_gcdnACA_lemmas.
Lemma mathcomp_boot_div_muln_divCA_gcd_lemmas : ltac:(let t := type of @mathcomp.boot.div.muln_divCA_gcd in exact t). Proof. meson [@mathcomp.boot.div.dvdn_gcdl; @mathcomp.boot.div.dvdn_gcdr; @Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.div.muln_divCA]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.muln_divCA_gcd lemmas". Abort.
Print Assumptions mathcomp_boot_div_muln_divCA_gcd_lemmas.
Lemma mathcomp_boot_div_lcm0n_lemmas : ltac:(let t := type of @mathcomp.boot.div.lcm0n in exact t). Proof. meson [@mathcomp.boot.div.div0n]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.lcm0n lemmas". Abort.
Print Assumptions mathcomp_boot_div_lcm0n_lemmas.
Lemma mathcomp_boot_div_lcmn0_lemmas : ltac:(let t := type of @mathcomp.boot.div.lcmn0 in exact t). Proof. meson [@mathcomp.boot.div.lcm0n; @mathcomp.boot.div.lcmnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.lcmn0 lemmas". Abort.
Print Assumptions mathcomp_boot_div_lcmn0_lemmas.
Lemma mathcomp_boot_div_lcmn1_lemmas : ltac:(let t := type of @mathcomp.boot.div.lcmn1 in exact t). Proof. meson [@mathcomp.boot.div.lcm1n; @mathcomp.boot.div.lcmnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.lcmn1 lemmas". Abort.
Print Assumptions mathcomp_boot_div_lcmn1_lemmas.
Lemma mathcomp_boot_div_muln_lcm_gcd_lemmas : ltac:(let t := type of @mathcomp.boot.div.muln_lcm_gcd in exact t). Proof. meson [@mathcomp.boot.div.divnK; @mathcomp.boot.div.dvdn_gcdr; @mathcomp.boot.div.dvdn_mull; @mathcomp.boot.eqtype.eqP; @mathcomp.boot.eqtype.eq_refl; @Corelib.ssr.ssrbool.is_true_true]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.muln_lcm_gcd lemmas". Abort.
Print Assumptions mathcomp_boot_div_muln_lcm_gcd_lemmas.
Lemma mathcomp_boot_div_lcmnCA_lemmas : ltac:(let t := type of @mathcomp.boot.div.lcmnCA in exact t). Proof. meson [@mathcomp.boot.div.lcmnA; @mathcomp.boot.div.lcmnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.lcmnCA lemmas". Abort.
Print Assumptions mathcomp_boot_div_lcmnCA_lemmas.
Lemma mathcomp_boot_div_lcmnAC_lemmas : ltac:(let t := type of @mathcomp.boot.div.lcmnAC in exact t). Proof. meson [@mathcomp.boot.div.lcmnA; @mathcomp.boot.div.lcmnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.lcmnAC lemmas". Abort.
Print Assumptions mathcomp_boot_div_lcmnAC_lemmas.
Lemma mathcomp_boot_div_lcmnACA_lemmas : ltac:(let t := type of @mathcomp.boot.div.lcmnACA in exact t). Proof. meson [@mathcomp.boot.div.lcmnA; @mathcomp.boot.div.lcmnCA]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.lcmnACA lemmas". Abort.
Print Assumptions mathcomp_boot_div_lcmnACA_lemmas.
Lemma mathcomp_boot_div_dvdn_lcmr_lemmas : ltac:(let t := type of @mathcomp.boot.div.dvdn_lcmr in exact t). Proof. meson [@mathcomp.boot.div.dvdn_lcml; @Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.div.lcmnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.dvdn_lcmr lemmas". Abort.
Print Assumptions mathcomp_boot_div_dvdn_lcmr_lemmas.
Lemma mathcomp_boot_div_lcmnMr_lemmas : ltac:(let t := type of @mathcomp.boot.div.lcmnMr in exact t). Proof. meson [@mathcomp.boot.div.lcmnMl; @mathcomp.boot.ssrnat.mulnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.lcmnMr lemmas". Abort.
Print Assumptions mathcomp_boot_div_lcmnMr_lemmas.
Lemma mathcomp_boot_div_coprimen2_lemmas : ltac:(let t := type of @mathcomp.boot.div.coprimen2 in exact t). Proof. meson [@mathcomp.boot.div.coprime2n; @mathcomp.boot.div.coprime_sym]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.coprimen2 lemmas". Abort.
Print Assumptions mathcomp_boot_div_coprimen2_lemmas.
Lemma mathcomp_boot_div_coprimenS_lemmas : ltac:(let t := type of @mathcomp.boot.div.coprimenS in exact t). Proof. meson [@mathcomp.boot.div.coprimeSn; @mathcomp.boot.div.coprime_sym; @Corelib.ssr.ssrbool.is_true_true]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.coprimenS lemmas". Abort.
Print Assumptions mathcomp_boot_div_coprimenS_lemmas.
Lemma mathcomp_boot_div_Gauss_dvdl_lemmas : ltac:(let t := type of @mathcomp.boot.div.Gauss_dvdl in exact t). Proof. meson [@mathcomp.boot.div.Gauss_dvdr; @mathcomp.boot.ssrnat.mulnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.Gauss_dvdl lemmas". Abort.
Print Assumptions mathcomp_boot_div_Gauss_dvdl_lemmas.
Lemma mathcomp_boot_div_Gauss_gcdl_lemmas : ltac:(let t := type of @mathcomp.boot.div.Gauss_gcdl in exact t). Proof. meson [@mathcomp.boot.div.Gauss_gcdr; @mathcomp.boot.ssrnat.mulnC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.Gauss_gcdl lemmas". Abort.
Print Assumptions mathcomp_boot_div_Gauss_gcdl_lemmas.
Lemma mathcomp_boot_div_coprimeXr_lemmas : ltac:(let t := type of @mathcomp.boot.div.coprimeXr in exact t). Proof. meson [@mathcomp.boot.div.coprimeXl; @mathcomp.boot.div.coprime_sym]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.div.coprimeXr lemmas". Abort.
Print Assumptions mathcomp_boot_div_coprimeXr_lemmas.
