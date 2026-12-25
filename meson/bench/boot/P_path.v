From Meson Require Import MesonFO.
From mathcomp Require Import all_boot.
Lemma mathcomp_boot_path_rotr_cycle_lemmas : ltac:(let t := type of @mathcomp.boot.path.rotr_cycle in exact t). Proof. meson [@mathcomp.boot.path.rot_cycle; @mathcomp.boot.seq.rotrK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.path.rotr_cycle lemmas". Abort.
Print Assumptions mathcomp_boot_path_rotr_cycle_lemmas.
Lemma mathcomp_boot_path_e_e'_subproof_alone : ltac:(let t := type of @mathcomp.boot.path.e_e'_subproof in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.path.e_e'_subproof alone". Abort.
Print Assumptions mathcomp_boot_path_e_e'_subproof_alone.
Lemma mathcomp_boot_path_e_e'_subproof_lemmas : ltac:(let t := type of @mathcomp.boot.path.e_e'_subproof in exact t). Proof. meson [@Corelib.ssr.ssrbool.inPhantom]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.path.e_e'_subproof lemmas". Abort.
Print Assumptions mathcomp_boot_path_e_e'_subproof_lemmas.
Lemma mathcomp_boot_path_sub_path_lemmas : ltac:(let t := type of @mathcomp.boot.path.sub_path in exact t). Proof. meson [@mathcomp.boot.seq.all_predT; @Corelib.ssr.ssrbool.in2W; @Corelib.ssr.ssrbool.inPhantom; @mathcomp.boot.path.sub_in_path]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.path.sub_path lemmas". Abort.
Print Assumptions mathcomp_boot_path_sub_path_lemmas.
Lemma mathcomp_boot_path_eq_path_lemmas : ltac:(let t := type of @mathcomp.boot.path.eq_path in exact t). Proof. meson [@mathcomp.boot.seq.all_predT; @mathcomp.boot.path.eq_in_path; @Corelib.ssr.ssrbool.in2W; @Corelib.ssr.ssrbool.inPhantom]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.path.eq_path lemmas". Abort.
Print Assumptions mathcomp_boot_path_eq_path_lemmas.
Lemma mathcomp_boot_path_order_path_min_lemmas : ltac:(let t := type of @mathcomp.boot.path.order_path_min in exact t). Proof. meson [@mathcomp.boot.seq.all_predT; @Corelib.ssr.ssrbool.in3W; @Corelib.ssr.ssrbool.inPhantom; @mathcomp.boot.path.order_path_min_in]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.path.order_path_min lemmas". Abort.
Print Assumptions mathcomp_boot_path_order_path_min_lemmas.
Lemma mathcomp_boot_path_leT_tr'_subproof_alone : ltac:(let t := type of @mathcomp.boot.path.leT_tr'_subproof in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.path.leT_tr'_subproof alone". Abort.
Print Assumptions mathcomp_boot_path_leT_tr'_subproof_alone.
Lemma mathcomp_boot_path_leT_tr'_subproof_lemmas : ltac:(let t := type of @mathcomp.boot.path.leT_tr'_subproof in exact t). Proof. meson [@Corelib.ssr.ssrbool.in3W; @Corelib.ssr.ssrbool.inPhantom]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.path.leT_tr'_subproof lemmas". Abort.
Print Assumptions mathcomp_boot_path_leT_tr'_subproof_lemmas.
Lemma mathcomp_boot_path_path_sortedE_lemmas : ltac:(let t := type of @mathcomp.boot.path.path_sortedE in exact t). Proof. meson [@mathcomp.boot.seq.all_predT; @Corelib.ssr.ssrbool.inPhantom; @mathcomp.boot.path.leT_tr'_subproof; @mathcomp.boot.path.path_sorted_inE]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.path.path_sortedE lemmas". Abort.
Print Assumptions mathcomp_boot_path_path_sortedE_lemmas.
Lemma mathcomp_boot_path_sorted_pairwise_lemmas : ltac:(let t := type of @mathcomp.boot.path.sorted_pairwise in exact t). Proof. meson [@mathcomp.boot.seq.all_predT; @Corelib.ssr.ssrbool.inPhantom; @mathcomp.boot.path.leT_tr'_subproof; @mathcomp.boot.path.sorted_pairwise_in]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.path.sorted_pairwise lemmas". Abort.
Print Assumptions mathcomp_boot_path_sorted_pairwise_lemmas.
Lemma mathcomp_boot_path_path_pairwise_lemmas : ltac:(let t := type of @mathcomp.boot.path.path_pairwise in exact t). Proof. meson [@mathcomp.boot.seq.all_predT; @Corelib.ssr.ssrbool.inPhantom; @mathcomp.boot.path.leT_tr'_subproof; @mathcomp.boot.path.path_pairwise_in]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.path.path_pairwise lemmas". Abort.
Print Assumptions mathcomp_boot_path_path_pairwise_lemmas.
Lemma mathcomp_boot_path_sorted_mask_lemmas : ltac:(let t := type of @mathcomp.boot.path.sorted_mask in exact t). Proof. meson [@mathcomp.boot.seq.all_predT; @Corelib.ssr.ssrbool.inPhantom; @mathcomp.boot.path.leT_tr'_subproof; @mathcomp.boot.path.sorted_mask_in]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.path.sorted_mask lemmas". Abort.
Print Assumptions mathcomp_boot_path_sorted_mask_lemmas.
Lemma mathcomp_boot_path_sorted_filter_lemmas : ltac:(let t := type of @mathcomp.boot.path.sorted_filter in exact t). Proof. meson [@mathcomp.boot.seq.all_predT; @Corelib.ssr.ssrbool.inPhantom; @mathcomp.boot.path.leT_tr'_subproof; @mathcomp.boot.path.sorted_filter_in]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.path.sorted_filter lemmas". Abort.
Print Assumptions mathcomp_boot_path_sorted_filter_lemmas.
Lemma mathcomp_boot_path_path_mask_lemmas : ltac:(let t := type of @mathcomp.boot.path.path_mask in exact t). Proof. meson [@mathcomp.boot.seq.all_predT; @Corelib.ssr.ssrbool.inPhantom; @mathcomp.boot.path.leT_tr'_subproof; @mathcomp.boot.path.path_mask_in]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.path.path_mask lemmas". Abort.
Print Assumptions mathcomp_boot_path_path_mask_lemmas.
Lemma mathcomp_boot_path_path_filter_lemmas : ltac:(let t := type of @mathcomp.boot.path.path_filter in exact t). Proof. meson [@mathcomp.boot.seq.all_predT; @Corelib.ssr.ssrbool.inPhantom; @mathcomp.boot.path.leT_tr'_subproof; @mathcomp.boot.path.path_filter_in]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.path.path_filter lemmas". Abort.
Print Assumptions mathcomp_boot_path_path_filter_lemmas.
Lemma mathcomp_boot_path_sorted_ltn_nth_lemmas : ltac:(let t := type of @mathcomp.boot.path.sorted_ltn_nth in exact t). Proof. meson [@mathcomp.boot.seq.all_predT; @Corelib.ssr.ssrbool.inPhantom; @mathcomp.boot.path.leT_tr'_subproof; @mathcomp.boot.path.sorted_ltn_nth_in]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.path.sorted_ltn_nth lemmas". Abort.
Print Assumptions mathcomp_boot_path_sorted_ltn_nth_lemmas.
Lemma mathcomp_boot_path_subseq_path_lemmas : ltac:(let t := type of @mathcomp.boot.path.subseq_path in exact t). Proof. meson [@Corelib.ssr.ssrbool.in3W; @mathcomp.boot.path.subseq_path_in]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.path.subseq_path lemmas". Abort.
Print Assumptions mathcomp_boot_path_subseq_path_lemmas.
Lemma mathcomp_boot_path_subseq_sorted_lemmas : ltac:(let t := type of @mathcomp.boot.path.subseq_sorted in exact t). Proof. meson [@Corelib.ssr.ssrbool.in3W; @mathcomp.boot.path.subseq_sorted_in]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.path.subseq_sorted lemmas". Abort.
Print Assumptions mathcomp_boot_path_subseq_sorted_lemmas.
Lemma mathcomp_boot_path_undup_path_lemmas : ltac:(let t := type of @mathcomp.boot.path.undup_path in exact t). Proof. meson [@mathcomp.boot.path.subseq_path; @mathcomp.boot.seq.undup_subseq]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.path.undup_path lemmas". Abort.
Print Assumptions mathcomp_boot_path_undup_path_lemmas.
Lemma mathcomp_boot_path_undup_sorted_lemmas : ltac:(let t := type of @mathcomp.boot.path.undup_sorted in exact t). Proof. meson [@mathcomp.boot.path.subseq_sorted; @mathcomp.boot.seq.undup_subseq]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.path.undup_sorted lemmas". Abort.
Print Assumptions mathcomp_boot_path_undup_sorted_lemmas.
Lemma mathcomp_boot_path_mem2lf_lemmas : ltac:(let t := type of @mathcomp.boot.path.mem2lf in exact t). Proof. meson [@Corelib.ssr.ssrbool.contraNF; @mathcomp.boot.path.mem2l]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.path.mem2lf lemmas". Abort.
Print Assumptions mathcomp_boot_path_mem2lf_lemmas.
Lemma mathcomp_boot_path_mem2rf_lemmas : ltac:(let t := type of @mathcomp.boot.path.mem2rf in exact t). Proof. meson [@Corelib.ssr.ssrbool.contraNF; @mathcomp.boot.path.mem2r]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.path.mem2rf lemmas". Abort.
Print Assumptions mathcomp_boot_path_mem2rf_lemmas.
Lemma mathcomp_boot_path_sorted_sort_lemmas : ltac:(let t := type of @mathcomp.boot.path.sorted_sort in exact t). Proof. meson [@mathcomp.boot.path.pairwise_sort; @mathcomp.boot.path.sorted_pairwise]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.path.sorted_sort lemmas". Abort.
Print Assumptions mathcomp_boot_path_sorted_sort_lemmas.
Lemma mathcomp_boot_path_merge_map_lemmas : ltac:(let t := type of @mathcomp.boot.path.merge_map in exact t). Proof. meson [@Corelib.ssr.ssrfun.esym; @mathcomp.boot.path.map_merge]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.path.merge_map lemmas". Abort.
Print Assumptions mathcomp_boot_path_merge_map_lemmas.
Lemma mathcomp_boot_path_sort_map_lemmas : ltac:(let t := type of @mathcomp.boot.path.sort_map in exact t). Proof. meson [@Corelib.ssr.ssrfun.esym; @mathcomp.boot.path.map_sort]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.path.sort_map lemmas". Abort.
Print Assumptions mathcomp_boot_path_sort_map_lemmas.
Lemma mathcomp_boot_path_mem_sort_lemmas : ltac:(let t := type of @mathcomp.boot.path.mem_sort in exact t). Proof. meson [@mathcomp.boot.seq.permPl; @mathcomp.boot.seq.perm_mem; @mathcomp.boot.path.perm_sort]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.path.mem_sort lemmas". Abort.
Print Assumptions mathcomp_boot_path_mem_sort_lemmas.
Lemma mathcomp_boot_path_sort_uniq_lemmas : ltac:(let t := type of @mathcomp.boot.path.sort_uniq in exact t). Proof. meson [@mathcomp.boot.seq.permPl; @mathcomp.boot.path.perm_sort; @mathcomp.boot.seq.perm_uniq]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.path.sort_uniq lemmas". Abort.
Print Assumptions mathcomp_boot_path_sort_uniq_lemmas.
Lemma mathcomp_boot_path_trajectS_alone : ltac:(let t := type of @mathcomp.boot.path.trajectS in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.path.trajectS alone". Abort.
Print Assumptions mathcomp_boot_path_trajectS_alone.
Lemma mathcomp_boot_path_eq_fpath_lemmas : ltac:(let t := type of @mathcomp.boot.path.eq_fpath in exact t). Proof. meson [@mathcomp.boot.eqtype.eq_frel; @mathcomp.boot.path.eq_path]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.path.eq_fpath lemmas". Abort.
Print Assumptions mathcomp_boot_path_eq_fpath_lemmas.
Lemma mathcomp_boot_path_eq_fcycle_lemmas : ltac:(let t := type of @mathcomp.boot.path.eq_fcycle in exact t). Proof. meson [@mathcomp.boot.path.eq_cycle; @mathcomp.boot.eqtype.eq_frel]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.path.eq_fcycle lemmas". Abort.
Print Assumptions mathcomp_boot_path_eq_fcycle_lemmas.
Lemma mathcomp_boot_path_next_rotr_lemmas : ltac:(let t := type of @mathcomp.boot.path.next_rotr in exact t). Proof. meson [@mathcomp.boot.path.next_rot]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.path.next_rotr lemmas". Abort.
Print Assumptions mathcomp_boot_path_next_rotr_lemmas.
Lemma mathcomp_boot_path_prev_rotr_lemmas : ltac:(let t := type of @mathcomp.boot.path.prev_rotr in exact t). Proof. meson [@mathcomp.boot.path.prev_rot]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.path.prev_rotr lemmas". Abort.
Print Assumptions mathcomp_boot_path_prev_rotr_lemmas.
