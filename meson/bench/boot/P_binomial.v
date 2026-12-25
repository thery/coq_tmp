From Meson Require Import MesonFO.
From mathcomp Require Import all_boot.
Lemma mathcomp_boot_binomial_ffactE_alone : ltac:(let t := type of @mathcomp.boot.binomial.ffactE in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.binomial.ffactE alone". Abort.
Print Assumptions mathcomp_boot_binomial_ffactE_alone.
Lemma mathcomp_boot_binomial_ffactn0_alone : ltac:(let t := type of @mathcomp.boot.binomial.ffactn0 in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.binomial.ffactn0 alone". Abort.
Print Assumptions mathcomp_boot_binomial_ffactn0_alone.
Lemma mathcomp_boot_binomial_ffactnS_alone : ltac:(let t := type of @mathcomp.boot.binomial.ffactnS in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.binomial.ffactnS alone". Abort.
Print Assumptions mathcomp_boot_binomial_ffactnS_alone.
Lemma mathcomp_boot_binomial_ffactSS_alone : ltac:(let t := type of @mathcomp.boot.binomial.ffactSS in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.binomial.ffactSS alone". Abort.
Print Assumptions mathcomp_boot_binomial_ffactSS_alone.
Lemma mathcomp_boot_binomial_ffactn1_lemmas : ltac:(let t := type of @mathcomp.boot.binomial.ffactn1 in exact t). Proof. meson [@mathcomp.boot.ssrnat.muln1]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.binomial.ffactn1 lemmas". Abort.
Print Assumptions mathcomp_boot_binomial_ffactn1_lemmas.
Lemma mathcomp_boot_binomial_binS_alone : ltac:(let t := type of @mathcomp.boot.binomial.binS in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.binomial.binS alone". Abort.
Print Assumptions mathcomp_boot_binomial_binS_alone.
Lemma mathcomp_boot_binomial_bin_ffactd_lemmas : ltac:(let t := type of @mathcomp.boot.binomial.bin_ffactd in exact t). Proof. meson [@mathcomp.boot.binomial.bin_ffact; @mathcomp.boot.ssrnat.fact_gt0; @Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.div.mulnK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.binomial.bin_ffactd lemmas". Abort.
Print Assumptions mathcomp_boot_binomial_bin_ffactd_lemmas.
Lemma mathcomp_boot_binomial_mul_bin_left_lemmas : ltac:(let t := type of @mathcomp.boot.binomial.mul_bin_left in exact t). Proof. meson [@mathcomp.boot.binomial.mul_bin_diag; @mathcomp.boot.binomial.mul_bin_down]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.binomial.mul_bin_left lemmas". Abort.
Print Assumptions mathcomp_boot_binomial_mul_bin_left_lemmas.
Lemma mathcomp_boot_binomial_Pascal_lemmas : ltac:(let t := type of @mathcomp.boot.binomial.Pascal in exact t). Proof. meson [@mathcomp.boot.binomial.expnDn]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.binomial.Pascal lemmas". Abort.
Print Assumptions mathcomp_boot_binomial_Pascal_lemmas.
