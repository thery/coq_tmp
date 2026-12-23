From Meson Require Import MesonFO.
From mathcomp Require Import all_boot.
Lemma mathcomp_boot_prime_prime_gt1_lemmas : ltac:(let t := type of @mathcomp.boot.prime.prime_gt1 in exact t). Proof. meson [@mathcomp.boot.prime.primeP]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.prime.prime_gt1 lemmas". Abort.
Print Assumptions mathcomp_boot_prime_prime_gt1_lemmas.
Lemma mathcomp_boot_prime_prime_gt0_lemmas : ltac:(let t := type of @mathcomp.boot.prime.prime_gt0 in exact t). Proof. meson [@mathcomp.boot.ssrnat.ltnW; @mathcomp.boot.prime.prime_gt1]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.prime.prime_gt0 lemmas". Abort.
Print Assumptions mathcomp_boot_prime_prime_gt0_lemmas.
Lemma mathcomp_boot_prime_odd_prime_gt2_lemmas : ltac:(let t := type of @mathcomp.boot.prime.odd_prime_gt2 in exact t). Proof. meson [@mathcomp.boot.ssrnat.odd_gt2; @mathcomp.boot.prime.prime_gt1]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.prime.odd_prime_gt2 lemmas". Abort.
Print Assumptions mathcomp_boot_prime_odd_prime_gt2_lemmas.
Lemma mathcomp_boot_prime_Euclid_dvd_prod_lemmas : ltac:(let t := type of @mathcomp.boot.prime.Euclid_dvd_prod in exact t). Proof. meson [@mathcomp.boot.prime.Euclid_dvd1; @mathcomp.boot.prime.Euclid_dvdM; @mathcomp.boot.bigop.big_morph]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.prime.Euclid_dvd_prod lemmas". Abort.
Print Assumptions mathcomp_boot_prime_Euclid_dvd_prod_lemmas.
Lemma mathcomp_boot_prime_pdiv_leq_lemmas : ltac:(let t := type of @mathcomp.boot.prime.pdiv_leq in exact t). Proof. meson [@mathcomp.boot.div.dvdn_leq; @Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.prime.pdiv_dvd]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.prime.pdiv_leq lemmas". Abort.
Print Assumptions mathcomp_boot_prime_pdiv_leq_lemmas.
Lemma mathcomp_boot_prime_max_pdiv_leq_lemmas : ltac:(let t := type of @mathcomp.boot.prime.max_pdiv_leq in exact t). Proof. meson [@mathcomp.boot.div.dvdn_leq; @Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.prime.max_pdiv_dvd]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.prime.max_pdiv_leq lemmas". Abort.
Print Assumptions mathcomp_boot_prime_max_pdiv_leq_lemmas.
Lemma mathcomp_boot_prime_logn0_lemmas : ltac:(let t := type of @mathcomp.boot.prime.logn0 in exact t). Proof. meson [@Corelib.ssr.ssrbool.if_same]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.prime.logn0 lemmas". Abort.
Print Assumptions mathcomp_boot_prime_logn0_lemmas.
Lemma mathcomp_boot_prime_trunc_log0n_alone : ltac:(let t := type of @mathcomp.boot.prime.trunc_log0n in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.prime.trunc_log0n alone". Abort.
Print Assumptions mathcomp_boot_prime_trunc_log0n_alone.
Lemma mathcomp_boot_prime_trunc_log1n_alone : ltac:(let t := type of @mathcomp.boot.prime.trunc_log1n in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.prime.trunc_log1n alone". Abort.
Print Assumptions mathcomp_boot_prime_trunc_log1n_alone.
Lemma mathcomp_boot_prime_up_lognn_lemmas : ltac:(let t := type of @mathcomp.boot.prime.up_lognn in exact t). Proof. meson [@Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.ssrnat.leqnn; @mathcomp.boot.prime.up_log_eq]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.prime.up_lognn lemmas". Abort.
Print Assumptions mathcomp_boot_prime_up_lognn_lemmas.
Lemma mathcomp_boot_prime_negnK_lemmas : ltac:(let t := type of @mathcomp.boot.prime.negnK in exact t). Proof. meson [@Corelib.ssr.ssrbool.negbK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.prime.negnK lemmas". Abort.
Print Assumptions mathcomp_boot_prime_negnK_lemmas.
Lemma mathcomp_boot_prime_part_gt0_lemmas : ltac:(let t := type of @mathcomp.boot.prime.part_gt0 in exact t). Proof. meson [@mathcomp.boot.prime.pfactor_gt0; @mathcomp.boot.bigop.prodn_gt0]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.prime.part_gt0 lemmas". Abort.
Print Assumptions mathcomp_boot_prime_part_gt0_lemmas.
Lemma mathcomp_boot_prime_eq_partn_lemmas : ltac:(let t := type of @mathcomp.boot.prime.eq_partn in exact t). Proof. meson [@mathcomp.boot.prime.eq_in_partn]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.prime.eq_partn lemmas". Abort.
Print Assumptions mathcomp_boot_prime_eq_partn_lemmas.
Lemma mathcomp_boot_prime_partnNK_lemmas : ltac:(let t := type of @mathcomp.boot.prime.partnNK in exact t). Proof. meson [@mathcomp.boot.prime.eq_partn; @mathcomp.boot.prime.negnK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.prime.partnNK lemmas". Abort.
Print Assumptions mathcomp_boot_prime_partnNK_lemmas.
Lemma mathcomp_boot_prime_eq_pnat_lemmas : ltac:(let t := type of @mathcomp.boot.prime.eq_pnat in exact t). Proof. meson [@mathcomp.boot.prime.eq_in_pnat]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.prime.eq_pnat lemmas". Abort.
Print Assumptions mathcomp_boot_prime_eq_pnat_lemmas.
Lemma mathcomp_boot_prime_pnatNK_lemmas : ltac:(let t := type of @mathcomp.boot.prime.pnatNK in exact t). Proof. meson [@mathcomp.boot.prime.eq_pnat; @mathcomp.boot.prime.negnK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.prime.pnatNK lemmas". Abort.
Print Assumptions mathcomp_boot_prime_pnatNK_lemmas.
Lemma mathcomp_boot_prime_pi_ofM_lemmas : ltac:(let t := type of @mathcomp.boot.prime.pi_ofM in exact t). Proof. meson [@mathcomp.boot.prime.primesM]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.prime.pi_ofM lemmas". Abort.
Print Assumptions mathcomp_boot_prime_pi_ofM_lemmas.
Lemma mathcomp_boot_prime_sub_pnat_coprime_lemmas : ltac:(let t := type of @mathcomp.boot.prime.sub_pnat_coprime in exact t). Proof. meson [@Corelib.ssr.ssrbool.in1W; @mathcomp.boot.prime.pnat_coprime; @mathcomp.boot.prime.sub_in_pnat]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.prime.sub_pnat_coprime lemmas". Abort.
Print Assumptions mathcomp_boot_prime_sub_pnat_coprime_lemmas.
Lemma mathcomp_boot_prime_coprime_partC_lemmas : ltac:(let t := type of @mathcomp.boot.prime.coprime_partC in exact t). Proof. meson [@mathcomp.boot.prime.part_pnat; @mathcomp.boot.prime.pnat_coprime]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.prime.coprime_partC lemmas". Abort.
Print Assumptions mathcomp_boot_prime_coprime_partC_lemmas.
Lemma mathcomp_boot_prime_divisors_id_lemmas : ltac:(let t := type of @mathcomp.boot.prime.divisors_id in exact t). Proof. meson [@mathcomp.boot.prime.dvdn_divisors; @mathcomp.boot.div.dvdnn]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.prime.divisors_id lemmas". Abort.
Print Assumptions mathcomp_boot_prime_divisors_id_lemmas.
