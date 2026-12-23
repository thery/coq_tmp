From Meson Require Import MesonFO.
From mathcomp Require Import all_boot.
Lemma mathcomp_boot_tuple_in_tupleE_alone : ltac:(let t := type of @mathcomp.boot.tuple.in_tupleE in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.in_tupleE alone". Abort.
Print Assumptions mathcomp_boot_tuple_in_tupleE_alone.
Lemma mathcomp_boot_tuple_rcons_tupleP_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.rcons_tupleP in exact t). Proof. meson [@mathcomp.boot.eqtype.eq_refl; @mathcomp.boot.seq.size_rcons; @mathcomp.boot.tuple.size_tuple]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.rcons_tupleP lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_rcons_tupleP_lemmas.
Lemma mathcomp_boot_tuple_nseq_tupleP_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.nseq_tupleP in exact t). Proof. meson [@mathcomp.boot.eqtype.eq_refl; @mathcomp.boot.seq.size_nseq]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.nseq_tupleP lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_nseq_tupleP_lemmas.
Lemma mathcomp_boot_tuple_iota_tupleP_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.iota_tupleP in exact t). Proof. meson [@mathcomp.boot.eqtype.eq_refl; @mathcomp.boot.seq.size_iota]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.iota_tupleP lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_iota_tupleP_lemmas.
Lemma mathcomp_boot_tuple_behead_tupleP_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.behead_tupleP in exact t). Proof. meson [@mathcomp.boot.eqtype.eq_refl; @mathcomp.boot.seq.size_behead; @mathcomp.boot.tuple.size_tuple]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.behead_tupleP lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_behead_tupleP_lemmas.
Lemma mathcomp_boot_tuple_belast_tupleP_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.belast_tupleP in exact t). Proof. meson [@mathcomp.boot.eqtype.eq_refl; @mathcomp.boot.seq.size_belast; @mathcomp.boot.tuple.size_tuple]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.belast_tupleP lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_belast_tupleP_lemmas.
Lemma mathcomp_boot_tuple_cat_tupleP_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.cat_tupleP in exact t). Proof. meson [@mathcomp.boot.eqtype.eq_refl; @mathcomp.boot.seq.size_cat; @mathcomp.boot.tuple.size_tuple]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.cat_tupleP lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_cat_tupleP_lemmas.
Lemma mathcomp_boot_tuple_take_tupleP_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.take_tupleP in exact t). Proof. meson [@mathcomp.boot.eqtype.eq_refl; @Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.seq.size_take; @mathcomp.boot.tuple.size_tuple]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.take_tupleP lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_take_tupleP_lemmas.
Lemma mathcomp_boot_tuple_drop_tupleP_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.drop_tupleP in exact t). Proof. meson [@mathcomp.boot.eqtype.eq_refl; @mathcomp.boot.seq.size_drop; @mathcomp.boot.tuple.size_tuple]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.drop_tupleP lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_drop_tupleP_lemmas.
Lemma mathcomp_boot_tuple_rev_tupleP_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.rev_tupleP in exact t). Proof. meson [@mathcomp.boot.eqtype.eq_refl; @mathcomp.boot.seq.size_rev; @mathcomp.boot.tuple.size_tuple]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.rev_tupleP lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_rev_tupleP_lemmas.
Lemma mathcomp_boot_tuple_rot_tupleP_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.rot_tupleP in exact t). Proof. meson [@mathcomp.boot.eqtype.eq_refl; @mathcomp.boot.seq.size_rot; @mathcomp.boot.tuple.size_tuple]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.rot_tupleP lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_rot_tupleP_lemmas.
Lemma mathcomp_boot_tuple_rotr_tupleP_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.rotr_tupleP in exact t). Proof. meson [@mathcomp.boot.eqtype.eq_refl; @mathcomp.boot.seq.size_rotr; @mathcomp.boot.tuple.size_tuple]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.rotr_tupleP lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_rotr_tupleP_lemmas.
Lemma mathcomp_boot_tuple_map_tupleP_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.map_tupleP in exact t). Proof. meson [@mathcomp.boot.eqtype.eq_refl; @mathcomp.boot.seq.size_map; @mathcomp.boot.tuple.size_tuple]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.map_tupleP lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_map_tupleP_lemmas.
Lemma mathcomp_boot_tuple_scanl_tupleP_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.scanl_tupleP in exact t). Proof. meson [@mathcomp.boot.eqtype.eq_refl; @mathcomp.boot.seq.size_scanl; @mathcomp.boot.tuple.size_tuple]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.scanl_tupleP lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_scanl_tupleP_lemmas.
Lemma mathcomp_boot_tuple_pairmap_tupleP_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.pairmap_tupleP in exact t). Proof. meson [@mathcomp.boot.eqtype.eq_refl; @mathcomp.boot.seq.size_pairmap; @mathcomp.boot.tuple.size_tuple]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.pairmap_tupleP lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_pairmap_tupleP_lemmas.
Lemma mathcomp_boot_tuple_zip_tupleP_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.zip_tupleP in exact t). Proof. meson [@mathcomp.boot.eqtype.eq_refl; @mathcomp.boot.ssrnat.leqnn; @mathcomp.boot.seq.size1_zip; @mathcomp.boot.tuple.size_tuple]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.zip_tupleP lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_zip_tupleP_lemmas.
Lemma mathcomp_boot_tuple_allpairs_tupleP_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.allpairs_tupleP in exact t). Proof. meson [@mathcomp.boot.eqtype.eq_refl; @mathcomp.boot.seq.size_allpairs; @mathcomp.boot.tuple.size_tuple]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.allpairs_tupleP lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_allpairs_tupleP_lemmas.
Lemma mathcomp_boot_tuple_sort_tupleP_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.sort_tupleP in exact t). Proof. meson [@mathcomp.boot.eqtype.eq_refl; @mathcomp.boot.path.size_sort; @mathcomp.boot.tuple.size_tuple]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.sort_tupleP lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_sort_tupleP_lemmas.
Lemma mathcomp_boot_tuple_tnth0_alone : ltac:(let t := type of @mathcomp.boot.tuple.tnth0 in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.tnth0 alone". Abort.
Print Assumptions mathcomp_boot_tuple_tnth0_alone.
Lemma mathcomp_boot_tuple_tnthS_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.tnthS in exact t). Proof. meson [@mathcomp.boot.tuple.tnth_nth]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.tnthS lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_tnthS_lemmas.
Lemma mathcomp_boot_tuple_theadE_alone : ltac:(let t := type of @mathcomp.boot.tuple.theadE in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.theadE alone". Abort.
Print Assumptions mathcomp_boot_tuple_theadE_alone.
Lemma mathcomp_boot_tuple_memtE_alone : ltac:(let t := type of @mathcomp.boot.tuple.memtE in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.memtE alone". Abort.
Print Assumptions mathcomp_boot_tuple_memtE_alone.
Lemma mathcomp_boot_tuple_enum_tupleP_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.enum_tupleP in exact t). Proof. meson [@mathcomp.boot.fintype.cardE; @mathcomp.boot.eqtype.eq_refl]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.enum_tupleP lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_enum_tupleP_lemmas.
Lemma mathcomp_boot_tuple_val_ord_tuple_alone : ltac:(let t := type of @mathcomp.boot.tuple.val_ord_tuple in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.val_ord_tuple alone". Abort.
Print Assumptions mathcomp_boot_tuple_val_ord_tuple_alone.
Lemma mathcomp_boot_tuple_tuple_map_ord_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.tuple_map_ord in exact t). Proof. meson [@mathcomp.boot.tuple.map_tnth_enum; @mathcomp.boot.eqtype.val_inj]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.tuple_map_ord lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_tuple_map_ord_lemmas.
Lemma mathcomp_boot_tuple_tnth_ord_tuple_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.tnth_ord_tuple in exact t). Proof. meson [@mathcomp.boot.fintype.nth_ord_enum; @mathcomp.boot.tuple.tnth_nth; @mathcomp.boot.tuple.val_ord_tuple]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.tnth_ord_tuple lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_tnth_ord_tuple_lemmas.
Lemma mathcomp_boot_tuple_nth_mktuple_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.nth_mktuple in exact t). Proof. meson [@mathcomp.boot.tuple.tnth_mktuple; @mathcomp.boot.tuple.tnth_nth]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.nth_mktuple lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_nth_mktuple_lemmas.
Lemma mathcomp_boot_tuple_widen_bseq_id_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.widen_bseq_id in exact t). Proof. meson [@mathcomp.boot.eqtype.val_inj]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.widen_bseq_id lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_widen_bseq_id_lemmas.
Lemma mathcomp_boot_tuple_widen_bseqK_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.widen_bseqK in exact t). Proof. meson [@mathcomp.boot.eqtype.val_inj]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.widen_bseqK lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_widen_bseqK_lemmas.
Lemma mathcomp_boot_tuple_widen_bseq_trans_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.widen_bseq_trans in exact t). Proof. meson [@mathcomp.boot.ssrnat.leq_trans; @mathcomp.boot.eqtype.val_inj]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.widen_bseq_trans lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_widen_bseq_trans_lemmas.
Lemma mathcomp_boot_tuple_size_widen_bseq_alone : ltac:(let t := type of @mathcomp.boot.tuple.size_widen_bseq in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.size_widen_bseq alone". Abort.
Print Assumptions mathcomp_boot_tuple_size_widen_bseq_alone.
Lemma mathcomp_boot_tuple_in_bseqE_alone : ltac:(let t := type of @mathcomp.boot.tuple.in_bseqE in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.in_bseqE alone". Abort.
Print Assumptions mathcomp_boot_tuple_in_bseqE_alone.
Lemma mathcomp_boot_tuple_widen_bseq_in_bseq_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.widen_bseq_in_bseq in exact t). Proof. meson [@mathcomp.boot.tuple.size_bseq; @mathcomp.boot.eqtype.val_inj]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.widen_bseq_in_bseq lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_widen_bseq_in_bseq_lemmas.
Lemma mathcomp_boot_tuple_rcons_bseqP_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.rcons_bseqP in exact t). Proof. meson [@Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.ssrnat.ltnS; @mathcomp.boot.tuple.size_bseq; @mathcomp.boot.seq.size_rcons]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.rcons_bseqP lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_rcons_bseqP_lemmas.
Lemma mathcomp_boot_tuple_behead_bseqP_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.behead_bseqP in exact t). Proof. meson [@mathcomp.boot.ssrnat.leq_sub2r; @mathcomp.boot.seq.size_behead; @mathcomp.boot.tuple.size_bseq; @mathcomp.boot.ssrnat.subn1]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.behead_bseqP lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_behead_bseqP_lemmas.
Lemma mathcomp_boot_tuple_belast_bseqP_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.belast_bseqP in exact t). Proof. meson [@mathcomp.boot.seq.size_belast; @mathcomp.boot.tuple.size_bseq]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.belast_bseqP lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_belast_bseqP_lemmas.
Lemma mathcomp_boot_tuple_cat_bseqP_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.cat_bseqP in exact t). Proof. meson [@mathcomp.boot.ssrnat.leq_add; @mathcomp.boot.tuple.size_bseq; @mathcomp.boot.seq.size_cat]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.cat_bseqP lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_cat_bseqP_lemmas.
Lemma mathcomp_boot_tuple_take_bseqP_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.take_bseqP in exact t). Proof. meson [@mathcomp.boot.ssrnat.geq_minr; @Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.ssrnat.leq_trans; @mathcomp.boot.tuple.size_bseq; @mathcomp.boot.seq.size_take_min]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.take_bseqP lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_take_bseqP_lemmas.
Lemma mathcomp_boot_tuple_drop_bseqP_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.drop_bseqP in exact t). Proof. meson [@mathcomp.boot.ssrnat.leq_sub2r; @mathcomp.boot.tuple.size_bseq; @mathcomp.boot.seq.size_drop]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.drop_bseqP lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_drop_bseqP_lemmas.
Lemma mathcomp_boot_tuple_rev_bseqP_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.rev_bseqP in exact t). Proof. meson [@Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.tuple.size_bseq; @mathcomp.boot.seq.size_rev]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.rev_bseqP lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_rev_bseqP_lemmas.
Lemma mathcomp_boot_tuple_rot_bseqP_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.rot_bseqP in exact t). Proof. meson [@Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.tuple.size_bseq; @mathcomp.boot.seq.size_rot]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.rot_bseqP lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_rot_bseqP_lemmas.
Lemma mathcomp_boot_tuple_rotr_bseqP_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.rotr_bseqP in exact t). Proof. meson [@Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.tuple.size_bseq; @mathcomp.boot.seq.size_rotr]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.rotr_bseqP lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_rotr_bseqP_lemmas.
Lemma mathcomp_boot_tuple_map_bseqP_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.map_bseqP in exact t). Proof. meson [@Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.tuple.size_bseq; @mathcomp.boot.seq.size_map]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.map_bseqP lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_map_bseqP_lemmas.
Lemma mathcomp_boot_tuple_scanl_bseqP_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.scanl_bseqP in exact t). Proof. meson [@Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.tuple.size_bseq; @mathcomp.boot.seq.size_scanl]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.scanl_bseqP lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_scanl_bseqP_lemmas.
Lemma mathcomp_boot_tuple_pairmap_bseqP_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.pairmap_bseqP in exact t). Proof. meson [@Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.tuple.size_bseq; @mathcomp.boot.seq.size_pairmap]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.pairmap_bseqP lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_pairmap_bseqP_lemmas.
Lemma mathcomp_boot_tuple_allpairs_bseqP_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.allpairs_bseqP in exact t). Proof. meson [@mathcomp.boot.ssrnat.leq_mul; @mathcomp.boot.seq.size_allpairs; @mathcomp.boot.tuple.size_bseq]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.allpairs_bseqP lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_allpairs_bseqP_lemmas.
Lemma mathcomp_boot_tuple_sort_bseqP_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.sort_bseqP in exact t). Proof. meson [@Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.tuple.size_bseq; @mathcomp.boot.path.size_sort]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.sort_bseqP lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_sort_bseqP_lemmas.
Lemma mathcomp_boot_tuple_membsE_alone : ltac:(let t := type of @mathcomp.boot.tuple.membsE in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.membsE alone". Abort.
Print Assumptions mathcomp_boot_tuple_membsE_alone.
Lemma mathcomp_boot_tuple_bseq_tagged_tupleK_lemmas : ltac:(let t := type of @mathcomp.boot.tuple.bseq_tagged_tupleK in exact t). Proof. meson [@mathcomp.boot.eqtype.val_inj]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.tuple.bseq_tagged_tupleK lemmas". Abort.
Print Assumptions mathcomp_boot_tuple_bseq_tagged_tupleK_lemmas.
