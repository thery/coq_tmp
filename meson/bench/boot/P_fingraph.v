From Meson Require Import MesonFO.
From mathcomp Require Import all_boot.
Lemma mathcomp_boot_fingraph_rgraphK_lemmas : ltac:(let t := type of @mathcomp.boot.fingraph.rgraphK in exact t). Proof. meson [@mathcomp.boot.fintype.mem_enum]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fingraph.rgraphK lemmas". Abort.
Print Assumptions mathcomp_boot_fingraph_rgraphK_lemmas.
Lemma mathcomp_boot_fingraph_eq_connect0_lemmas : ltac:(let t := type of @mathcomp.boot.fingraph.eq_connect0 in exact t). Proof. meson [@mathcomp.boot.fingraph.connect0]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fingraph.eq_connect0 lemmas". Abort.
Print Assumptions mathcomp_boot_fingraph_eq_connect0_lemmas.
Lemma mathcomp_boot_fingraph_same_connect_lemmas : ltac:(let t := type of @mathcomp.boot.fingraph.same_connect in exact t). Proof. meson [@mathcomp.boot.fingraph.connect_trans; @Corelib.ssr.ssrbool.sym_left_transitive]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fingraph.same_connect lemmas". Abort.
Print Assumptions mathcomp_boot_fingraph_same_connect_lemmas.
Lemma mathcomp_boot_fingraph_same_connect_r_lemmas : ltac:(let t := type of @mathcomp.boot.fingraph.same_connect_r in exact t). Proof. meson [@mathcomp.boot.fingraph.connect_trans; @Corelib.ssr.ssrbool.sym_right_transitive]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fingraph.same_connect_r lemmas". Abort.
Print Assumptions mathcomp_boot_fingraph_same_connect_r_lemmas.
Lemma mathcomp_boot_fingraph_same_connect1_lemmas : ltac:(let t := type of @mathcomp.boot.fingraph.same_connect1 in exact t). Proof. meson [@mathcomp.boot.fingraph.connect1; @mathcomp.boot.fingraph.same_connect]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fingraph.same_connect1 lemmas". Abort.
Print Assumptions mathcomp_boot_fingraph_same_connect1_lemmas.
Lemma mathcomp_boot_fingraph_same_connect1r_lemmas : ltac:(let t := type of @mathcomp.boot.fingraph.same_connect1r in exact t). Proof. meson [@mathcomp.boot.fingraph.connect1; @mathcomp.boot.fingraph.same_connect_r]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fingraph.same_connect1r lemmas". Abort.
Print Assumptions mathcomp_boot_fingraph_same_connect1r_lemmas.
Lemma mathcomp_boot_fingraph_root_root_lemmas : ltac:(let t := type of @mathcomp.boot.fingraph.root_root in exact t). Proof. meson [@mathcomp.boot.fingraph.connect_root; @Corelib.ssr.ssrfun.esym; @mathcomp.boot.fingraph.rootP]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fingraph.root_root lemmas". Abort.
Print Assumptions mathcomp_boot_fingraph_root_root_lemmas.
Lemma mathcomp_boot_fingraph_roots_root_lemmas : ltac:(let t := type of @mathcomp.boot.fingraph.roots_root in exact t). Proof. meson [@mathcomp.boot.eqtype.eqP; @mathcomp.boot.fingraph.root_root]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fingraph.roots_root lemmas". Abort.
Print Assumptions mathcomp_boot_fingraph_roots_root_lemmas.
Lemma mathcomp_boot_fingraph_same_connect_rev_lemmas : ltac:(let t := type of @mathcomp.boot.fingraph.same_connect_rev in exact t). Proof. meson [@mathcomp.boot.fingraph.connect_rev]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fingraph.same_connect_rev lemmas". Abort.
Print Assumptions mathcomp_boot_fingraph_same_connect_rev_lemmas.
Lemma mathcomp_boot_fingraph_connect_closed_lemmas : ltac:(let t := type of @mathcomp.boot.fingraph.connect_closed in exact t). Proof. meson [@mathcomp.boot.fingraph.connect1; @mathcomp.boot.fingraph.same_connect_r]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fingraph.connect_closed lemmas". Abort.
Print Assumptions mathcomp_boot_fingraph_connect_closed_lemmas.
Lemma mathcomp_boot_fingraph_subset_closure_lemmas : ltac:(let t := type of @mathcomp.boot.fingraph.subset_closure in exact t). Proof. meson [@mathcomp.boot.fingraph.mem_closure; @mathcomp.boot.fintype.subsetP]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fingraph.subset_closure lemmas". Abort.
Print Assumptions mathcomp_boot_fingraph_subset_closure_lemmas.
Lemma mathcomp_boot_fingraph_fconnect_finv_lemmas : ltac:(let t := type of @mathcomp.boot.fingraph.fconnect_finv in exact t). Proof. meson [@mathcomp.boot.fingraph.fconnect_iter]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fingraph.fconnect_finv lemmas". Abort.
Print Assumptions mathcomp_boot_fingraph_fconnect_finv_lemmas.
Lemma mathcomp_boot_fingraph_size_orbit_lemmas : ltac:(let t := type of @mathcomp.boot.fingraph.size_orbit in exact t). Proof. meson [@mathcomp.boot.path.size_traject]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fingraph.size_orbit lemmas". Abort.
Print Assumptions mathcomp_boot_fingraph_size_orbit_lemmas.
Lemma mathcomp_boot_fingraph_in_orbit_lemmas : ltac:(let t := type of @mathcomp.boot.fingraph.in_orbit in exact t). Proof. meson [@mathcomp.boot.fingraph.connect0; @mathcomp.boot.fingraph.fconnect_orbit]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fingraph.in_orbit lemmas". Abort.
Print Assumptions mathcomp_boot_fingraph_in_orbit_lemmas.
Lemma mathcomp_boot_fingraph_finv_in_lemmas : ltac:(let t := type of @mathcomp.boot.fingraph.finv_in in exact t). Proof. meson [@Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.ssrnat.iter_in]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fingraph.finv_in lemmas". Abort.
Print Assumptions mathcomp_boot_fingraph_finv_in_lemmas.
Lemma mathcomp_boot_fingraph_finv_f_in_lemmas : ltac:(let t := type of @mathcomp.boot.fingraph.finv_f_in in exact t). Proof. meson [@mathcomp.boot.fingraph.f_finv_in; @Corelib.ssr.ssrbool.inPhantom; @Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.ssrnat.iter_in]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fingraph.finv_f_in lemmas". Abort.
Print Assumptions mathcomp_boot_fingraph_finv_f_in_lemmas.
Lemma mathcomp_boot_fingraph_finv_inj_lemmas : ltac:(let t := type of @mathcomp.boot.fingraph.finv_inj in exact t). Proof. meson [@Corelib.ssr.ssrfun.can_inj; @mathcomp.boot.fingraph.f_finv]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fingraph.finv_inj lemmas". Abort.
Print Assumptions mathcomp_boot_fingraph_finv_inj_lemmas.
Lemma mathcomp_boot_fingraph_fcard_finv_lemmas : ltac:(let t := type of @mathcomp.boot.fingraph.fcard_finv in exact t). Proof. meson [@mathcomp.boot.fingraph.eq_n_comp; @mathcomp.boot.fingraph.fconnect_sym; @mathcomp.boot.fingraph.same_fconnect_finv]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fingraph.fcard_finv lemmas". Abort.
Print Assumptions mathcomp_boot_fingraph_fcard_finv_lemmas.
Lemma mathcomp_boot_fingraph_fclosed1_lemmas : ltac:(let t := type of @mathcomp.boot.fingraph.fclosed1 in exact t). Proof. meson [@mathcomp.boot.eqtype.eq_refl]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fingraph.fclosed1 lemmas". Abort.
Print Assumptions mathcomp_boot_fingraph_fclosed1_lemmas.
Lemma mathcomp_boot_fingraph_same_fconnect1_lemmas : ltac:(let t := type of @mathcomp.boot.fingraph.same_fconnect1 in exact t). Proof. meson [@mathcomp.boot.eqtype.eq_refl; @mathcomp.boot.fingraph.fconnect_sym; @mathcomp.boot.fingraph.same_connect1]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fingraph.same_fconnect1 lemmas". Abort.
Print Assumptions mathcomp_boot_fingraph_same_fconnect1_lemmas.
Lemma mathcomp_boot_fingraph_same_fconnect1_r_lemmas : ltac:(let t := type of @mathcomp.boot.fingraph.same_fconnect1_r in exact t). Proof. meson [@mathcomp.boot.eqtype.eq_refl; @mathcomp.boot.fingraph.fconnect_sym; @mathcomp.boot.fingraph.same_connect1r]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fingraph.same_fconnect1_r lemmas". Abort.
Print Assumptions mathcomp_boot_fingraph_same_fconnect1_r_lemmas.
Lemma mathcomp_boot_fingraph_finv_cycle_lemmas : ltac:(let t := type of @mathcomp.boot.fingraph.finv_cycle in exact t). Proof. meson [@mathcomp.boot.fingraph.finv_in; @mathcomp.boot.path.mem_fcycle]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fingraph.finv_cycle lemmas". Abort.
Print Assumptions mathcomp_boot_fingraph_finv_cycle_lemmas.
Lemma mathcomp_boot_fingraph_iter_finv_cycle_lemmas : ltac:(let t := type of @mathcomp.boot.fingraph.iter_finv_cycle in exact t). Proof. meson [@Corelib.ssr.ssrbool.inPhantom; @mathcomp.boot.path.inj_cycle; @mathcomp.boot.fingraph.iter_finv_in; @mathcomp.boot.path.mem_fcycle]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fingraph.iter_finv_cycle lemmas". Abort.
Print Assumptions mathcomp_boot_fingraph_iter_finv_cycle_lemmas.
Lemma mathcomp_boot_fingraph_fpath_finv_cycle_lemmas : ltac:(let t := type of @mathcomp.boot.fingraph.fpath_finv_cycle in exact t). Proof. meson [@mathcomp.boot.fingraph.fpath_finv_in; @Corelib.ssr.ssrbool.inPhantom; @mathcomp.boot.path.inj_cycle; @mathcomp.boot.path.mem_fcycle]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fingraph.fpath_finv_cycle lemmas". Abort.
Print Assumptions mathcomp_boot_fingraph_fpath_finv_cycle_lemmas.
Lemma mathcomp_boot_fingraph_fpath_finv_f_cycle_lemmas : ltac:(let t := type of @mathcomp.boot.fingraph.fpath_finv_f_cycle in exact t). Proof. meson [@mathcomp.boot.fingraph.fpath_finv_f_in; @Corelib.ssr.ssrbool.inPhantom; @mathcomp.boot.path.inj_cycle; @mathcomp.boot.path.mem_fcycle]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fingraph.fpath_finv_f_cycle lemmas". Abort.
Print Assumptions mathcomp_boot_fingraph_fpath_finv_f_cycle_lemmas.
Lemma mathcomp_boot_fingraph_fpath_f_finv_cycle_lemmas : ltac:(let t := type of @mathcomp.boot.fingraph.fpath_f_finv_cycle in exact t). Proof. meson [@mathcomp.boot.fingraph.fpath_f_finv_in; @Corelib.ssr.ssrbool.inPhantom; @mathcomp.boot.path.inj_cycle; @mathcomp.boot.path.mem_fcycle]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fingraph.fpath_f_finv_cycle lemmas". Abort.
Print Assumptions mathcomp_boot_fingraph_fpath_f_finv_cycle_lemmas.
Lemma mathcomp_boot_fingraph_froot_id_lemmas : ltac:(let t := type of @mathcomp.boot.fingraph.froot_id in exact t). Proof. meson [@mathcomp.boot.eqtype.eqP; @mathcomp.boot.fingraph.froots_id]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fingraph.froot_id lemmas". Abort.
Print Assumptions mathcomp_boot_fingraph_froot_id_lemmas.
Lemma mathcomp_boot_fingraph_eq_fconnect_lemmas : ltac:(let t := type of @mathcomp.boot.fingraph.eq_fconnect in exact t). Proof. meson [@mathcomp.boot.fingraph.eq_connect; @mathcomp.boot.eqtype.eq_frel]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fingraph.eq_fconnect lemmas". Abort.
Print Assumptions mathcomp_boot_fingraph_eq_fconnect_lemmas.
Lemma mathcomp_boot_fingraph_eq_fcard_lemmas : ltac:(let t := type of @mathcomp.boot.fingraph.eq_fcard in exact t). Proof. meson [@mathcomp.boot.fingraph.eq_fconnect; @mathcomp.boot.eqtype.eq_frel; @mathcomp.boot.fingraph.eq_n_comp]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fingraph.eq_fcard lemmas". Abort.
Print Assumptions mathcomp_boot_fingraph_eq_fcard_lemmas.
Lemma mathcomp_boot_fingraph_eq_froot_lemmas : ltac:(let t := type of @mathcomp.boot.fingraph.eq_froot in exact t). Proof. meson [@mathcomp.boot.eqtype.eq_frel; @mathcomp.boot.fingraph.eq_root]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fingraph.eq_froot lemmas". Abort.
Print Assumptions mathcomp_boot_fingraph_eq_froot_lemmas.
Lemma mathcomp_boot_fingraph_eq_froots_lemmas : ltac:(let t := type of @mathcomp.boot.fingraph.eq_froots in exact t). Proof. meson [@mathcomp.boot.eqtype.eq_frel; @mathcomp.boot.fingraph.eq_roots]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fingraph.eq_froots lemmas". Abort.
Print Assumptions mathcomp_boot_fingraph_eq_froots_lemmas.
Lemma mathcomp_boot_fingraph_finv_inv_lemmas : ltac:(let t := type of @mathcomp.boot.fingraph.finv_inv in exact t). Proof. meson [@mathcomp.boot.fingraph.f_finv; @mathcomp.boot.fingraph.finv_eq_can]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fingraph.finv_inv lemmas". Abort.
Print Assumptions mathcomp_boot_fingraph_finv_inv_lemmas.
Lemma mathcomp_boot_fingraph_order_finv_lemmas : ltac:(let t := type of @mathcomp.boot.fingraph.order_finv in exact t). Proof. meson [@mathcomp.boot.fintype.eq_card; @mathcomp.boot.fingraph.same_fconnect_finv]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.fingraph.order_finv lemmas". Abort.
Print Assumptions mathcomp_boot_fingraph_order_finv_lemmas.
