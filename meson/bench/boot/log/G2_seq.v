From Meson.bench.boot Require Import Pass2.
Elpi boot_pass2 "mathcomp.boot.seq.size0nil".
Elpi boot_pass2 "mathcomp.boot.seq.size_behead".
Elpi boot_pass2 "mathcomp.boot.seq.size_nseq" "mathcomp.boot.ssrnat.addn0" "mathcomp.boot.seq.size_ncons".
Elpi boot_pass2 "mathcomp.boot.seq.nseqD" "mathcomp.boot.seq.cat_nseq" "mathcomp.boot.ssrnat.iterD".
Elpi boot_pass2 "mathcomp.boot.seq.cat_nilp".
Elpi boot_pass2 "mathcomp.boot.seq.size_rcons" "mathcomp.boot.ssrnat.addnC" "mathcomp.boot.seq.cats1" "mathcomp.boot.seq.size_cat".
Elpi boot_pass2 "mathcomp.boot.seq.belast_rcons" "mathcomp.boot.seq.belast_cat" "mathcomp.boot.seq.cats1" "mathcomp.boot.seq.lastI".
Elpi boot_pass2 "mathcomp.boot.seq.if_nth" "mathcomp.boot.seq.nth_default".
Elpi boot_pass2 "mathcomp.boot.seq.nth_nil".
Elpi boot_pass2 "mathcomp.boot.seq.nth_seq1".
Elpi boot_pass2 "mathcomp.boot.seq.nth_last" "mathcomp.boot.seq.last_nth".
Elpi boot_pass2 "mathcomp.boot.seq.nth_behead".
Elpi boot_pass2 "mathcomp.boot.seq.nth_rcons_default" "mathcomp.boot.ssrnat.leqnn" "mathcomp.boot.ssrnat.ltnW" "mathcomp.boot.seq.nth_default" "mathcomp.boot.seq.nth_rcons".
Elpi boot_pass2 "mathcomp.boot.seq.set_nth_nil".
Elpi boot_pass2 "mathcomp.boot.seq.set_set_nth" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.seq.eq_from_nth" "mathcomp.boot.ssrnat.maxnA" "mathcomp.boot.ssrnat.maxnCA" "mathcomp.boot.ssrnat.maxnn" "mathcomp.boot.seq.nth_set_nth" "mathcomp.boot.seq.size_set_nth".
Elpi boot_pass2 "mathcomp.boot.seq.size_filter_gt0" "mathcomp.boot.seq.has_count" "mathcomp.boot.seq.size_filter".
Elpi boot_pass2 "mathcomp.boot.seq.all_nseqb" "mathcomp.boot.seq.all_nseq" "mathcomp.boot.ssrnat.eqb0" "Corelib.ssr.ssrbool.implybE".
Elpi boot_pass2 "mathcomp.boot.seq.hasNfind" "mathcomp.boot.seq.find_size" "mathcomp.boot.seq.has_find".
Elpi boot_pass2 "mathcomp.boot.seq.filter_rcons" "mathcomp.boot.seq.cats0" "mathcomp.boot.seq.cats1" "mathcomp.boot.seq.filter_cat".
Elpi boot_pass2 "mathcomp.boot.seq.count_cat" "mathcomp.boot.seq.filter_cat" "mathcomp.boot.seq.size_cat" "mathcomp.boot.seq.size_filter".
Elpi boot_pass2 "mathcomp.boot.seq.has_rcons" "mathcomp.boot.seq.cats1" "mathcomp.boot.seq.has_cat" "mathcomp.boot.seq.has_seq1" "Corelib.ssr.ssrbool.orbC".
Elpi boot_pass2 "mathcomp.boot.seq.all_rcons" "mathcomp.boot.seq.all_cat" "mathcomp.boot.seq.all_seq1" "Corelib.ssr.ssrbool.andbC" "mathcomp.boot.seq.cats1".
Elpi boot_pass2 "mathcomp.boot.seq.find_predT".
Elpi boot_pass2 "mathcomp.boot.seq.eq_count" "mathcomp.boot.seq.eq_filter" "mathcomp.boot.seq.size_filter".
Elpi boot_pass2 "mathcomp.boot.seq.eq_has" "mathcomp.boot.seq.eq_count" "mathcomp.boot.seq.has_count".
Elpi boot_pass2 "mathcomp.boot.seq.eq_all" "mathcomp.boot.seq.all_count" "mathcomp.boot.seq.eq_count".
Elpi boot_pass2 "mathcomp.boot.seq.sub_has" "mathcomp.boot.seq.has_find" "mathcomp.boot.ssrnat.leq_ltn_trans" "mathcomp.boot.seq.sub_find".
Elpi boot_pass2 "mathcomp.boot.seq.sub_all" "mathcomp.boot.seq.all_count" "mathcomp.boot.seq.count_size" "mathcomp.boot.ssrnat.eqn_leq" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.ssrnat.leq_trans" "mathcomp.boot.seq.sub_count".
Elpi boot_pass2 "mathcomp.boot.seq.count_pred0" "mathcomp.boot.seq.filter_pred0" "mathcomp.boot.seq.size_filter".
Elpi boot_pass2 "mathcomp.boot.seq.has_pred0" "mathcomp.boot.seq.count_pred0" "mathcomp.boot.seq.has_count".
Elpi boot_pass2 "mathcomp.boot.seq.all_pred0" "mathcomp.boot.seq.all_count" "mathcomp.boot.seq.count_pred0" "mathcomp.boot.eqtype.eq_sym".
Elpi boot_pass2 "mathcomp.boot.seq.all_predT" "mathcomp.boot.seq.all_count" "mathcomp.boot.seq.count_predT" "mathcomp.boot.eqtype.eq_refl".
Elpi boot_pass2 "mathcomp.boot.seq.allT" "mathcomp.boot.seq.all_predT" "mathcomp.boot.seq.eq_all".
Elpi boot_pass2 "mathcomp.boot.seq.all_predI" "Corelib.ssr.ssrfun.can_inj" "mathcomp.boot.seq.eq_has" "mathcomp.boot.seq.has_predC" "mathcomp.boot.seq.has_predU" "Corelib.ssr.ssrbool.negbK" "Corelib.ssr.ssrbool.negb_and".
Elpi boot_pass2 "mathcomp.boot.seq.drop0".
Elpi boot_pass2 "mathcomp.boot.seq.drop1".
Elpi boot_pass2 "mathcomp.boot.seq.take0".
Elpi boot_pass2 "mathcomp.boot.seq.size_takel" "mathcomp.boot.ssrnat.addnK" "mathcomp.boot.seq.cat_take_drop" "mathcomp.boot.seq.size_cat" "mathcomp.boot.seq.size_drop" "mathcomp.boot.ssrnat.subKn".
Elpi boot_pass2 "mathcomp.boot.seq.size_take" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.ssrnat.ltnW" "mathcomp.boot.seq.size_takel" "mathcomp.boot.seq.take_oversize".
Elpi boot_pass2 "mathcomp.boot.seq.takel_cat" "mathcomp.boot.seq.cats0" "mathcomp.boot.ssrnat.subnn" "mathcomp.boot.seq.take0" "mathcomp.boot.seq.take_cat" "mathcomp.boot.seq.take_size".
Elpi boot_pass2 "mathcomp.boot.seq.nth_drop" "mathcomp.boot.ssrnat.addKn" "mathcomp.boot.seq.cat_take_drop" "mathcomp.boot.seq.drop_oversize" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.ssrnat.leq_addr" "mathcomp.boot.ssrnat.leq_trans" "mathcomp.boot.ssrnat.ltnNge" "mathcomp.boot.seq.nth_cat" "mathcomp.boot.seq.nth_default" "mathcomp.boot.seq.size_take".
Elpi boot_pass2 "mathcomp.boot.seq.nth_take" "mathcomp.boot.seq.cat_take_drop" "mathcomp.boot.seq.cats0" "mathcomp.boot.seq.nth_cat" "mathcomp.boot.seq.size_take" "mathcomp.boot.seq.take_cat".
Elpi boot_pass2 "mathcomp.boot.seq.take_nseq" "mathcomp.boot.seq.nseqD" "mathcomp.boot.seq.size_nseq" "mathcomp.boot.ssrnat.subnKC" "mathcomp.boot.seq.take_size_cat".
Elpi boot_pass2 "mathcomp.boot.seq.drop_nseq" "mathcomp.boot.seq.drop_oversize" "mathcomp.boot.seq.drop_size_cat" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.ssrnat.ltnW" "mathcomp.boot.seq.nseqD" "mathcomp.boot.seq.size_nseq" "mathcomp.boot.ssrnat.subnKC".
Elpi boot_pass2 "mathcomp.boot.seq.rot0" "mathcomp.boot.seq.cats0" "mathcomp.boot.seq.drop0" "mathcomp.boot.seq.take0".
Elpi boot_pass2 "mathcomp.boot.seq.size_rot" "mathcomp.boot.ssrnat.addnC" "mathcomp.boot.seq.cat_take_drop" "mathcomp.boot.seq.size_cat".
Elpi boot_pass2 "mathcomp.boot.seq.rot_oversize" "mathcomp.boot.seq.drop_oversize" "mathcomp.boot.seq.take_oversize".
Elpi boot_pass2 "mathcomp.boot.seq.has_rot" "mathcomp.boot.seq.cat_take_drop" "mathcomp.boot.seq.has_cat" "Corelib.ssr.ssrbool.orbC".
Elpi boot_pass2 "mathcomp.boot.seq.rot_size_cat" "mathcomp.boot.seq.drop_size_cat" "mathcomp.boot.seq.take_size_cat".
Elpi boot_pass2 "mathcomp.boot.seq.rotK" "mathcomp.boot.seq.cat_take_drop" "mathcomp.boot.seq.rot_size_cat" "mathcomp.boot.seq.size_drop" "mathcomp.boot.seq.size_rot".
Elpi boot_pass2 "mathcomp.boot.seq.catrevE" "mathcomp.boot.seq.catrev_catr".
Elpi boot_pass2 "mathcomp.boot.seq.rev_nilp" "mathcomp.boot.seq.size_rev".
Elpi boot_pass2 "mathcomp.boot.seq.rev_cat" "mathcomp.boot.seq.catrev_catl" "mathcomp.boot.seq.catrev_catr".
Elpi boot_pass2 "mathcomp.boot.seq.nth_rev" "mathcomp.boot.seq.cats1" "mathcomp.boot.ssrnat.leq_subr" "mathcomp.boot.ssrnat.ltnS" "mathcomp.boot.ssrnat.ltnn" "mathcomp.boot.seq.nth_cat" "mathcomp.boot.seq.rev_rcons" "mathcomp.boot.seq.size_rcons" "mathcomp.boot.ssrnat.subSS" "mathcomp.boot.ssrnat.subn0" "mathcomp.boot.ssrnat.subnSK" "mathcomp.boot.ssrnat.subnn".
Elpi boot_pass2 "mathcomp.boot.seq.count_rev" "mathcomp.boot.seq.filter_rev" "mathcomp.boot.seq.size_filter" "mathcomp.boot.seq.size_rev".
Elpi boot_pass2 "mathcomp.boot.seq.has_rev" "mathcomp.boot.seq.count_rev" "mathcomp.boot.seq.has_count".
Elpi boot_pass2 "mathcomp.boot.seq.all_rev" "mathcomp.boot.seq.all_count" "mathcomp.boot.seq.count_rev" "mathcomp.boot.seq.size_rev".
Elpi boot_pass2 "mathcomp.boot.seq.all_iff_and_ind".
Elpi boot_pass2 "mathcomp.boot.seq.rot1_cons" "mathcomp.boot.seq.cats1" "mathcomp.boot.seq.drop0" "mathcomp.boot.seq.take0".
Elpi boot_pass2 "mathcomp.boot.seq.rcons_inj" "mathcomp.boot.seq.rot1_cons" "mathcomp.boot.seq.rot_inj".
Elpi boot_pass2 "mathcomp.boot.seq.rcons_injl" "mathcomp.boot.seq.rcons_inj".
Elpi boot_pass2 "mathcomp.boot.seq.rcons_injr" "mathcomp.boot.seq.rcons_inj".
Elpi boot_pass2 "mathcomp.boot.seq.eqseq_rcons" "Corelib.ssr.ssrbool.andbC" "mathcomp.boot.eqtype.can_eq" "mathcomp.boot.seq.eqseq_cons" "mathcomp.boot.seq.revK" "mathcomp.boot.seq.rev_rcons".
Elpi boot_pass2 "mathcomp.boot.seq.size_eq0" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.seq.nilP" "Corelib.ssr.ssrbool.sameP".
Elpi boot_pass2 "mathcomp.boot.seq.nilpE".
Elpi boot_pass2 "mathcomp.boot.seq.has_filter" "mathcomp.boot.seq.has_count" "mathcomp.boot.ssrnat.lt0n" "mathcomp.boot.seq.size_eq0" "mathcomp.boot.seq.size_filter".
Elpi boot_pass2 "mathcomp.boot.seq.forall_cons" "mathcomp.boot.eqtype.eq_refl" "Corelib.ssr.ssrbool.inPhantom" "mathcomp.boot.seq.in_cons" "Corelib.ssr.ssrbool.is_true_true" "Corelib.ssr.ssrbool.orbT" "mathcomp.boot.eqtype.predU1P".
Elpi boot_pass2 "mathcomp.boot.seq.exists_cons" "mathcomp.boot.eqtype.eq_refl" "mathcomp.boot.seq.in_cons" "Corelib.ssr.ssrbool.is_true_true" "Corelib.ssr.ssrbool.orbT" "mathcomp.boot.eqtype.predU1P".
Elpi boot_pass2 "mathcomp.boot.seq.mem_rcons" "mathcomp.boot.seq.cats1" "mathcomp.boot.seq.in_cons" "mathcomp.boot.seq.mem_cat" "mathcomp.boot.seq.mem_seq1" "Corelib.ssr.ssrbool.orbC".
Elpi boot_pass2 "mathcomp.boot.seq.mem_head" "mathcomp.boot.eqtype.predU1l".
Elpi boot_pass2 "mathcomp.boot.seq.mem_last" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.seq.lastI" "mathcomp.boot.seq.mem_head" "mathcomp.boot.seq.mem_rcons".
Elpi boot_pass2 "mathcomp.boot.seq.mem_behead" "mathcomp.boot.eqtype.predU1r".
Elpi boot_pass2 "mathcomp.boot.seq.mem_belast" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.seq.lastI" "mathcomp.boot.seq.mem_behead" "mathcomp.boot.seq.mem_rcons".
Elpi boot_pass2 "mathcomp.boot.seq.mem_take" "mathcomp.boot.seq.cat_take_drop" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.seq.mem_cat".
Elpi boot_pass2 "mathcomp.boot.seq.mem_drop" "mathcomp.boot.seq.cat_take_drop" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.seq.mem_cat" "Corelib.ssr.ssrbool.orbT".
Elpi boot_pass2 "mathcomp.boot.seq.last_eq" "Corelib.ssr.ssrbool.negPf".
Elpi boot_pass2 "mathcomp.boot.seq.allss" "mathcomp.boot.seq.allP" "Corelib.ssr.ssrbool.inPhantom".
Elpi boot_pass2 "mathcomp.boot.seq.eq_in_count" "mathcomp.boot.seq.eq_in_filter" "Corelib.ssr.ssrbool.inPhantom" "mathcomp.boot.seq.size_filter".
Elpi boot_pass2 "mathcomp.boot.seq.eq_in_all" "mathcomp.boot.seq.all_count" "mathcomp.boot.seq.eq_in_count" "Corelib.ssr.ssrbool.inPhantom".
Elpi boot_pass2 "mathcomp.boot.seq.eq_in_has" "mathcomp.boot.seq.eq_in_filter" "mathcomp.boot.seq.has_filter" "Corelib.ssr.ssrbool.inPhantom".
Elpi boot_pass2 "mathcomp.boot.seq.eq_has_r" "mathcomp.boot.seq.hasP".
Elpi boot_pass2 "mathcomp.boot.seq.eq_all_r" "mathcomp.boot.seq.eq_has_r" "mathcomp.boot.seq.has_predC" "Corelib.ssr.ssrbool.negb_inj".
Elpi boot_pass2 "mathcomp.boot.seq.has_sym" "mathcomp.boot.seq.hasP".
Elpi boot_pass2 "mathcomp.boot.seq.has_pred1" "mathcomp.boot.seq.eq_has" "mathcomp.boot.seq.has_sym" "mathcomp.boot.seq.mem_seq1" "Corelib.ssr.ssrbool.orbF".
Elpi boot_pass2 "mathcomp.boot.seq.all_pred1_constant" "Corelib.ssr.ssrbool.andP" "mathcomp.boot.eqtype.eqP".
Elpi boot_pass2 "mathcomp.boot.seq.all_pred1_nseq" "mathcomp.boot.seq.all_nseq" "mathcomp.boot.eqtype.eq_refl" "Corelib.ssr.ssrbool.is_true_true" "Corelib.ssr.ssrbool.orbT".
Elpi boot_pass2 "mathcomp.boot.seq.mem_nseq" "mathcomp.boot.eqtype.eq_sym" "mathcomp.boot.seq.has_nseq" "mathcomp.boot.seq.has_pred1".
Elpi boot_pass2 "mathcomp.boot.seq.uniq_catC" "Corelib.ssr.ssrbool.andbA" "Corelib.ssr.ssrbool.andbC" "Corelib.ssr.ssrbool.andbCA" "mathcomp.boot.seq.cat_uniq" "mathcomp.boot.seq.has_sym".
Elpi boot_pass2 "mathcomp.boot.seq.uniq_catCA" "mathcomp.boot.seq.catA" "mathcomp.boot.seq.cat_uniq" "mathcomp.boot.seq.has_cat" "Corelib.ssr.ssrbool.orbC" "mathcomp.boot.seq.uniq_catC".
Elpi boot_pass2 "mathcomp.boot.seq.rot_uniq" "mathcomp.boot.seq.cat_take_drop" "mathcomp.boot.seq.uniq_catC".
Elpi boot_pass2 "mathcomp.boot.seq.filter_pred1_uniq" "mathcomp.boot.seq.all_pred1P" "mathcomp.boot.seq.count_uniq_mem" "mathcomp.boot.seq.filter_all" "mathcomp.boot.seq.size_filter".
Elpi boot_pass2 "mathcomp.boot.seq.undup_nil" "mathcomp.boot.seq.mem_undup".
Elpi boot_pass2 "mathcomp.boot.seq.undup_rcons" "mathcomp.boot.seq.cats1" "mathcomp.boot.seq.eq_filter" "mathcomp.boot.seq.mem_seq1" "mathcomp.boot.seq.undup_cat".
Elpi boot_pass2 "mathcomp.boot.seq.count_undup" "mathcomp.boot.seq.filter_undup" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.seq.size_filter" "mathcomp.boot.seq.size_undup".
Elpi boot_pass2 "mathcomp.boot.seq.nth_index" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.seq.has_pred1" "mathcomp.boot.seq.nth_find".
Elpi boot_pass2 "mathcomp.boot.seq.index_inj" "Corelib.ssr.ssrbool.inPhantom" "mathcomp.boot.seq.nth_index".
Elpi boot_pass2 "mathcomp.boot.seq.index_cat" "mathcomp.boot.seq.find_cat" "mathcomp.boot.seq.has_pred1".
Elpi boot_pass2 "mathcomp.boot.seq.index_ltn" "mathcomp.boot.seq.find_ltn" "mathcomp.boot.seq.has_pred1".
Elpi boot_pass2 "mathcomp.boot.seq.in_take" "mathcomp.boot.seq.has_pred1" "mathcomp.boot.seq.has_take".
Elpi boot_pass2 "mathcomp.boot.seq.index_nth" "mathcomp.boot.seq.index_ltn" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.ssrnat.leqnn" "mathcomp.boot.ssrnat.ltnS" "mathcomp.boot.seq.mem_nth" "mathcomp.boot.seq.nth_take" "mathcomp.boot.seq.size_take".
Elpi boot_pass2 "mathcomp.boot.seq.index_head" "mathcomp.boot.eqtype.eq_refl".
Elpi boot_pass2 "mathcomp.boot.seq.index_last" "mathcomp.boot.ssrnat.addn0" "mathcomp.boot.seq.cats1" "mathcomp.boot.eqtype.eq_refl" "mathcomp.boot.seq.index_cat" "mathcomp.boot.seq.lastI" "mathcomp.boot.seq.rcons_uniq" "mathcomp.boot.seq.size_belast".
Elpi boot_pass2 "mathcomp.boot.seq.nth_uniq" "mathcomp.boot.eqtype.can_in_eq" "Corelib.ssr.ssrbool.inPhantom" "mathcomp.boot.seq.nthK".
Elpi boot_pass2 "mathcomp.boot.seq.mem_rot" "mathcomp.boot.seq.cat_take_drop" "mathcomp.boot.seq.mem_cat" "Corelib.ssr.ssrbool.orbC".
Elpi boot_pass2 "mathcomp.boot.seq.drop_index" "mathcomp.boot.seq.drop_nth" "mathcomp.boot.seq.index_mem" "mathcomp.boot.seq.nth_index".
Elpi boot_pass2 "mathcomp.boot.seq.index_pivot" "mathcomp.boot.ssrnat.addn0" "mathcomp.boot.eqtype.eq_refl" "mathcomp.boot.seq.index_cat".
Elpi boot_pass2 "mathcomp.boot.seq.take_pivot" "mathcomp.boot.seq.index_pivot" "mathcomp.boot.seq.take_size_cat".
Elpi boot_pass2 "mathcomp.boot.seq.rev_pivot" "mathcomp.boot.seq.cat_rcons" "mathcomp.boot.seq.rev_cat" "mathcomp.boot.seq.rev_cons".
Elpi boot_pass2 "mathcomp.boot.seq.eqseq_pivot2l" "Corelib.ssr.ssrbool.andP" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.eqtype.eq_refl" "mathcomp.boot.seq.eqseq_cat" "mathcomp.boot.seq.eqseq_cons" "Corelib.ssr.ssrbool.idP" "mathcomp.boot.seq.index_pivot".
Elpi boot_pass2 "mathcomp.boot.seq.eqseq_pivot2r" "Corelib.ssr.ssrbool.andbC" "mathcomp.boot.eqtype.can_eq" "mathcomp.boot.seq.eqseq_pivot2l" "mathcomp.boot.seq.mem_rev" "mathcomp.boot.seq.revK" "mathcomp.boot.seq.rev_pivot".
Elpi boot_pass2 "mathcomp.boot.seq.eqseq_pivotl" "mathcomp.boot.ssrnat.addnS" "mathcomp.boot.ssrnat.addn_eq0" "Corelib.ssr.ssrbool.andP" "Corelib.ssr.ssrfun.congr1" "mathcomp.boot.seq.count_cat" "mathcomp.boot.seq.count_memPn" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.eqtype.eq_refl" "mathcomp.boot.seq.eqseq_pivot2l" "Corelib.ssr.ssrfun.esym" "Corelib.ssr.ssrbool.idP".
Elpi boot_pass2 "mathcomp.boot.seq.eqseq_pivotr" "mathcomp.boot.eqtype.eq_sym" "mathcomp.boot.seq.eqseq_pivotl".
Elpi boot_pass2 "mathcomp.boot.seq.uniq_eqseq_pivotl" "Corelib.ssr.ssrbool.andP" "mathcomp.boot.seq.eqseq_pivotl" "mathcomp.boot.seq.mem_cat" "Corelib.ssr.ssrbool.norP" "mathcomp.boot.seq.uniq_catC".
Elpi boot_pass2 "mathcomp.boot.seq.uniq_eqseq_pivotr" "mathcomp.boot.eqtype.eq_sym" "mathcomp.boot.seq.uniq_eqseq_pivotl".
Elpi boot_pass2 "mathcomp.boot.seq.rot_index" "mathcomp.boot.seq.drop_index".
Elpi boot_pass2 "mathcomp.boot.seq.inE" "Corelib.ssr.ssrbool.inE" "mathcomp.boot.seq.in_cons" "mathcomp.boot.seq.mem_seq1".
Elpi boot_pass2 "mathcomp.boot.seq.count_set_nth" "mathcomp.boot.ssrnat.addn0" "mathcomp.boot.ssrnat.addnA" "mathcomp.boot.ssrnat.addnAC" "mathcomp.boot.ssrnat.addnK" "mathcomp.boot.seq.cat_nseq" "mathcomp.boot.seq.cat_take_drop" "mathcomp.boot.seq.count_cat" "mathcomp.boot.seq.count_nseq" "mathcomp.boot.seq.drop_nth" "mathcomp.boot.eqtype.eqP" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.ssrnat.ltnW" "mathcomp.boot.ssrnat.muln0" "mathcomp.boot.ssrnat.muln1" "mathcomp.boot.seq.set_nthE" "mathcomp.boot.ssrnat.subn0" "mathcomp.boot.ssrnat.subn_eq0".
Elpi boot_pass2 "mathcomp.boot.seq.count_set_nth_ltn" "mathcomp.boot.ssrnat.addn0" "mathcomp.boot.seq.count_set_nth" "mathcomp.boot.eqtype.eqP" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.ssrnat.ltnW" "mathcomp.boot.ssrnat.muln0" "mathcomp.boot.ssrnat.muln1" "mathcomp.boot.ssrnat.subn_eq0".
Elpi boot_pass2 "mathcomp.boot.seq.count_set_nthF" "mathcomp.boot.ssrnat.addn0" "mathcomp.boot.seq.count_set_nth" "mathcomp.boot.ssrnat.mul0n" "mathcomp.boot.ssrnat.muln1" "Corelib.ssr.ssrbool.negbTE" "mathcomp.boot.seq.nth_default" "mathcomp.boot.ssrnat.subn0".
Elpi boot_pass2 "mathcomp.boot.seq.headI".
Elpi boot_pass2 "mathcomp.boot.seq.nth_rcons_cat_find" "mathcomp.boot.ssrnat.addn0" "mathcomp.boot.seq.cat_rcons" "mathcomp.boot.seq.find_cat" "mathcomp.boot.ssrnat.ltnn" "Corelib.ssr.ssrbool.negPf" "mathcomp.boot.seq.nth_cat" "mathcomp.boot.ssrnat.subnn".
Elpi boot_pass2 "mathcomp.boot.seq.incr_nth_inj" "Corelib.ssr.ssrfun.congr1" "mathcomp.boot.eqtype.contra_eq" "mathcomp.boot.eqtype.eq_refl" "mathcomp.boot.ssrnat.eqn_add2r" "mathcomp.boot.eqtype.ifN_eqC" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.seq.nth_incr_nth".
Elpi boot_pass2 "mathcomp.boot.seq.incr_nthC" "mathcomp.boot.ssrnat.addnCA" "mathcomp.boot.seq.eq_from_nth" "Corelib.ssr.ssrbool.if_neg" "mathcomp.boot.ssrnat.leqNgt" "mathcomp.boot.ssrnat.maxnAC" "mathcomp.boot.seq.nth_incr_nth" "mathcomp.boot.seq.size_incr_nth".
Elpi boot_pass2 "mathcomp.boot.seq.perm_sym" "mathcomp.boot.seq.permP".
Elpi boot_pass2 "mathcomp.boot.seq.perm_catC" "mathcomp.boot.ssrnat.addnC" "mathcomp.boot.seq.count_cat" "mathcomp.boot.seq.permP" "mathcomp.boot.seq.permPl".
Elpi boot_pass2 "mathcomp.boot.seq.perm_cat2l" "mathcomp.boot.seq.count_cat" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.ssrnat.eqn_add2l" "mathcomp.boot.seq.permP".
Elpi boot_pass2 "mathcomp.boot.seq.perm_catl" "mathcomp.boot.seq.permPl" "mathcomp.boot.seq.perm_cat2l".
Elpi boot_pass2 "mathcomp.boot.seq.perm_cons" "mathcomp.boot.seq.perm_cat2l".
Elpi boot_pass2 "mathcomp.boot.seq.perm_cat2r" "mathcomp.boot.seq.perm_cat2l" "mathcomp.boot.seq.perm_catC" "mathcomp.boot.seq.perm_sym".
Elpi boot_pass2 "mathcomp.boot.seq.perm_catr" "mathcomp.boot.seq.permPl" "mathcomp.boot.seq.perm_cat2r".
Elpi boot_pass2 "mathcomp.boot.seq.perm_cat" "mathcomp.boot.seq.perm_catl" "mathcomp.boot.seq.perm_catr" "mathcomp.boot.seq.perm_refl".
Elpi boot_pass2 "mathcomp.boot.seq.perm_catAC" "mathcomp.boot.seq.catA" "mathcomp.boot.seq.permPl" "mathcomp.boot.seq.perm_cat2l" "mathcomp.boot.seq.perm_catC" "mathcomp.boot.seq.perm_refl".
Elpi boot_pass2 "mathcomp.boot.seq.perm_catCA" "mathcomp.boot.seq.catA" "mathcomp.boot.seq.permPl" "mathcomp.boot.seq.perm_cat2r" "mathcomp.boot.seq.perm_catC" "mathcomp.boot.seq.perm_refl".
Elpi boot_pass2 "mathcomp.boot.seq.perm_catACA" "mathcomp.boot.seq.catA" "mathcomp.boot.seq.permPl" "mathcomp.boot.seq.perm_catAC" "mathcomp.boot.seq.perm_refl".
Elpi boot_pass2 "mathcomp.boot.seq.perm_rot" "mathcomp.boot.seq.cat_take_drop" "mathcomp.boot.seq.perm_catC".
Elpi boot_pass2 "mathcomp.boot.seq.perm_rev" "mathcomp.boot.seq.count_rev" "mathcomp.boot.seq.permP" "mathcomp.boot.seq.permPl".
Elpi boot_pass2 "mathcomp.boot.seq.perm_filter" "mathcomp.boot.seq.count_filter" "mathcomp.boot.seq.permP".
Elpi boot_pass2 "mathcomp.boot.seq.perm_size" "mathcomp.boot.seq.count_predT" "mathcomp.boot.seq.permP".
Elpi boot_pass2 "mathcomp.boot.seq.perm_mem" "mathcomp.boot.seq.has_count" "mathcomp.boot.seq.has_pred1" "mathcomp.boot.seq.permP".
Elpi boot_pass2 "mathcomp.boot.seq.perm_small_eq" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.eqtype.eq_refl" "mathcomp.boot.seq.mem_seq1" "mathcomp.boot.seq.perm_mem" "mathcomp.boot.seq.perm_size".
Elpi boot_pass2 "mathcomp.boot.seq.uniq_size_uniq" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.ssrnat.eqn_leq" "Corelib.ssr.ssrbool.idP" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.seq.leq_size_uniq" "mathcomp.boot.ssrnat.leqnn" "mathcomp.boot.seq.uniq_leq_size".
Elpi boot_pass2 "mathcomp.boot.seq.uniq_min_size" "mathcomp.boot.seq.allP" "Corelib.ssr.ssrbool.contraLR" "mathcomp.boot.eqtype.eqP" "Corelib.ssr.ssrbool.idP" "Corelib.ssr.ssrbool.inPhantom" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.seq.leq_size_uniq" "mathcomp.boot.ssrnat.ltnNge" "mathcomp.boot.seq.uniq_leq_size" "mathcomp.boot.seq.uniq_size_uniq".
Elpi boot_pass2 "mathcomp.boot.seq.eq_uniq" "mathcomp.boot.eqtype.eq_refl" "Corelib.ssr.ssrbool.idP" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.seq.uniq_size_uniq".
Elpi boot_pass2 "mathcomp.boot.seq.uniq_perm" "mathcomp.boot.seq.allP" "mathcomp.boot.seq.count_uniq_mem" "mathcomp.boot.eqtype.eqP" "Corelib.ssr.ssrbool.inPhantom".
Elpi boot_pass2 "mathcomp.boot.seq.perm_undup" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.seq.mem_undup" "mathcomp.boot.seq.undup_uniq" "mathcomp.boot.seq.uniq_perm".
Elpi boot_pass2 "mathcomp.boot.seq.count_mem_uniq" "mathcomp.boot.seq.allP" "mathcomp.boot.seq.count_uniq_mem" "mathcomp.boot.eqtype.eqP" "Corelib.ssr.ssrbool.inPhantom" "mathcomp.boot.seq.mem_undup" "mathcomp.boot.seq.perm_uniq" "mathcomp.boot.seq.undup_uniq".
Elpi boot_pass2 "mathcomp.boot.seq.eq_count_undup" "mathcomp.boot.seq.filter_undup" "Corelib.ssr.ssrbool.inPhantom" "mathcomp.boot.seq.mem_filter" "mathcomp.boot.seq.perm_size" "mathcomp.boot.seq.perm_undup" "mathcomp.boot.seq.size_filter".
Elpi boot_pass2 "mathcomp.boot.seq.catCA_perm_subst".
Elpi boot_pass2 "mathcomp.boot.seq.rotr_size_cat" "mathcomp.boot.ssrnat.addnK" "mathcomp.boot.seq.rot_size_cat" "mathcomp.boot.seq.size_cat".
Elpi boot_pass2 "mathcomp.boot.seq.rotrK" "mathcomp.boot.ssrnat.eqnP" "mathcomp.boot.ssrnat.ltnW" "mathcomp.boot.seq.rot0" "mathcomp.boot.seq.rotK" "mathcomp.boot.seq.rot_oversize" "mathcomp.boot.seq.size_rotr" "mathcomp.boot.ssrnat.subKn".
Elpi boot_pass2 "mathcomp.boot.seq.take_rev" "mathcomp.boot.seq.cat_take_drop" "mathcomp.boot.seq.cats0" "mathcomp.boot.ssrnat.eqnP" "mathcomp.boot.ssrnat.leq_min" "mathcomp.boot.ssrnat.ltnn" "mathcomp.boot.ssrnat.minnC" "mathcomp.boot.ssrnat.minnE" "mathcomp.boot.seq.rev_cat" "mathcomp.boot.seq.size_drop" "mathcomp.boot.seq.size_rev" "mathcomp.boot.ssrnat.subnn" "mathcomp.boot.seq.take0" "mathcomp.boot.seq.take_cat".
Elpi boot_pass2 "mathcomp.boot.seq.rev_take" "mathcomp.boot.seq.revK" "mathcomp.boot.seq.size_rev" "mathcomp.boot.seq.take_rev".
Elpi boot_pass2 "mathcomp.boot.seq.drop_rev" "mathcomp.boot.seq.cat_take_drop" "mathcomp.boot.seq.drop0" "mathcomp.boot.seq.drop_cat" "mathcomp.boot.ssrnat.eqnP" "mathcomp.boot.ssrnat.leq_min" "mathcomp.boot.ssrnat.ltnn" "mathcomp.boot.ssrnat.minnC" "mathcomp.boot.ssrnat.minnE" "mathcomp.boot.seq.rev_cat" "mathcomp.boot.seq.size_drop" "mathcomp.boot.seq.size_rev" "mathcomp.boot.ssrnat.subnn" "mathcomp.boot.seq.take0".
Elpi boot_pass2 "mathcomp.boot.seq.rev_drop" "mathcomp.boot.seq.drop_rev" "mathcomp.boot.seq.revK" "mathcomp.boot.seq.size_rev".
Elpi boot_pass2 "mathcomp.boot.seq.rev_rotr" "mathcomp.boot.seq.drop_rev" "mathcomp.boot.seq.rev_cat" "mathcomp.boot.seq.take_rev".
Elpi boot_pass2 "mathcomp.boot.seq.rev_rot" "Corelib.ssr.ssrfun.canLR" "mathcomp.boot.seq.revK" "mathcomp.boot.seq.rev_rotr".
Elpi boot_pass2 "mathcomp.boot.seq.rotD" "mathcomp.boot.ssrnat.addnK" "mathcomp.boot.seq.catA" "mathcomp.boot.seq.cat_take_drop" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.ssrnat.leq_addl" "mathcomp.boot.seq.rot_size_cat" "mathcomp.boot.seq.size_drop" "mathcomp.boot.seq.size_takel".
Elpi boot_pass2 "mathcomp.boot.seq.rot_add_mod" "mathcomp.boot.ssrnat.addnBA" "mathcomp.boot.ssrnat.addnK" "mathcomp.boot.ssrnat.ltnW" "mathcomp.boot.seq.rotD" "mathcomp.boot.seq.rotK" "mathcomp.boot.seq.size_rot" "mathcomp.boot.ssrnat.subnK".
Elpi boot_pass2 "mathcomp.boot.seq.rot_minn" "mathcomp.boot.ssrnat.leqW" "mathcomp.boot.seq.rot_oversize" "mathcomp.boot.seq.rot_size".
Elpi boot_pass2 "mathcomp.boot.seq.leq_rot_add" "mathcomp.boot.ssrnat.geq_minr" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.ssrnat.leq_add" "mathcomp.boot.ssrnat.leq_subLR".
Elpi boot_pass2 "mathcomp.boot.seq.rot_addC" "mathcomp.boot.ssrnat.addnC".
Elpi boot_pass2 "mathcomp.boot.seq.rot_rot_add" "mathcomp.boot.ssrnat.geq_minr" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.seq.rot_add_mod" "mathcomp.boot.seq.rot_minn" "mathcomp.boot.seq.size_rot".
Elpi boot_pass2 "mathcomp.boot.seq.rot_rot" "mathcomp.boot.seq.rot_addC" "mathcomp.boot.seq.rot_rot_add".
Elpi boot_pass2 "mathcomp.boot.seq.rot_rotr" "mathcomp.boot.seq.rot_rot" "mathcomp.boot.seq.size_rot".
Elpi boot_pass2 "mathcomp.boot.seq.rotr_rotr" "mathcomp.boot.seq.rot_rot" "mathcomp.boot.seq.size_rot".
Elpi boot_pass2 "mathcomp.boot.seq.mask0".
Elpi boot_pass2 "mathcomp.boot.seq.mask1".
Elpi boot_pass2 "mathcomp.boot.seq.mask_cons".
Elpi boot_pass2 "mathcomp.boot.seq.size_mask".
Elpi boot_pass2 "mathcomp.boot.seq.mask_cat".
Elpi boot_pass2 "mathcomp.boot.seq.mask_rcons" "mathcomp.boot.seq.cats1" "mathcomp.boot.seq.mask_cat".
Elpi boot_pass2 "mathcomp.boot.seq.has_mask_cons".
Elpi boot_pass2 "mathcomp.boot.seq.has_mask" "mathcomp.boot.seq.all_mask" "mathcomp.boot.seq.all_predC" "Corelib.ssr.ssrbool.contraTT".
Elpi boot_pass2 "mathcomp.boot.seq.rev_mask" "mathcomp.boot.seq.cats0" "mathcomp.boot.seq.cats1" "mathcomp.boot.seq.mask_rcons" "mathcomp.boot.seq.rev_cons" "mathcomp.boot.seq.size_rev".
Elpi boot_pass2 "mathcomp.boot.seq.mask_rot" "mathcomp.boot.seq.cat_take_drop" "mathcomp.boot.seq.mask_cat" "mathcomp.boot.seq.rot_size_cat" "mathcomp.boot.seq.size_drop" "mathcomp.boot.seq.size_mask" "mathcomp.boot.seq.size_take".
Elpi boot_pass2 "mathcomp.boot.seq.mem_mask_cons".
Elpi boot_pass2 "mathcomp.boot.seq.mem_mask" "mathcomp.boot.seq.has_mask" "mathcomp.boot.seq.has_pred1".
Elpi boot_pass2 "mathcomp.boot.seq.mem_mask_rot" "mathcomp.boot.seq.mask_rot" "mathcomp.boot.seq.mem_rot".
Elpi boot_pass2 "mathcomp.boot.seq.sub0seq" "Corelib.ssr.ssrbool.is_true_true".
Elpi boot_pass2 "mathcomp.boot.seq.mask_subseq" "mathcomp.boot.seq.subseqP".
Elpi boot_pass2 "mathcomp.boot.seq.cat_subseq" "mathcomp.boot.seq.mask_cat" "mathcomp.boot.seq.size_cat" "mathcomp.boot.seq.subseqP".
Elpi boot_pass2 "mathcomp.boot.seq.suffix_subseq" "mathcomp.boot.seq.cat_subseq" "mathcomp.boot.seq.sub0seq" "mathcomp.boot.seq.subseq_refl".
Elpi boot_pass2 "mathcomp.boot.seq.mem_subseq" "mathcomp.boot.seq.mem_mask" "mathcomp.boot.seq.subseqP".
Elpi boot_pass2 "mathcomp.boot.seq.size_subseq" "mathcomp.boot.seq.count_size" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.seq.size_mask" "mathcomp.boot.seq.subseqP".
Elpi boot_pass2 "mathcomp.boot.seq.size_subseq_leqif" "mathcomp.boot.seq.all_count" "mathcomp.boot.seq.all_pred1P" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.seq.eq_all" "mathcomp.boot.eqtype.eq_refl" "mathcomp.boot.eqtype.eqb_id" "Corelib.ssr.ssrbool.idP" "mathcomp.boot.ssrnat.leqnn" "mathcomp.boot.seq.mask_true" "mathcomp.boot.seq.size_mask" "mathcomp.boot.seq.size_subseq" "mathcomp.boot.seq.subseqP".
Elpi boot_pass2 "mathcomp.boot.seq.subseq_anti" "Corelib.ssr.ssrbool.andP" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.ssrnat.leqifP" "mathcomp.boot.ssrnat.ltnNge" "Corelib.ssr.ssrbool.negP" "mathcomp.boot.seq.size_subseq" "mathcomp.boot.seq.size_subseq_leqif".
Elpi boot_pass2 "mathcomp.boot.seq.subseq_cons" "mathcomp.boot.seq.suffix_subseq".
Elpi boot_pass2 "mathcomp.boot.seq.subseq_uniq" "mathcomp.boot.seq.mask_uniq" "mathcomp.boot.seq.subseqP".
Elpi boot_pass2 "mathcomp.boot.seq.subseq_rev" "Corelib.ssr.ssrbool.idP" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.seq.mask_subseq" "mathcomp.boot.seq.revK" "mathcomp.boot.seq.rev_mask" "mathcomp.boot.seq.subseqP".
Elpi boot_pass2 "mathcomp.boot.seq.subseq_cat2r" "mathcomp.boot.seq.rev_cat" "mathcomp.boot.seq.subseq_cat2l" "mathcomp.boot.seq.subseq_rev".
Elpi boot_pass2 "mathcomp.boot.seq.subseq_rot" "mathcomp.boot.seq.count_size" "mathcomp.boot.ssrnat.geq_minl" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.ssrnat.leq_trans" "mathcomp.boot.seq.mask_rot" "mathcomp.boot.seq.mask_subseq" "mathcomp.boot.seq.size_take_min" "mathcomp.boot.seq.subseqP".
Elpi boot_pass2 "mathcomp.boot.seq.perm_to_rem" "mathcomp.boot.seq.cat1s" "mathcomp.boot.seq.cat_take_drop" "mathcomp.boot.seq.drop_index" "mathcomp.boot.seq.perm_catCA" "mathcomp.boot.seq.perm_refl" "mathcomp.boot.seq.remE".
Elpi boot_pass2 "mathcomp.boot.seq.size_rem" "mathcomp.boot.seq.perm_size" "mathcomp.boot.seq.perm_to_rem".
Elpi boot_pass2 "mathcomp.boot.seq.mem_rem_uniq" "mathcomp.boot.seq.mem_filter" "mathcomp.boot.seq.rem_filter".
Elpi boot_pass2 "mathcomp.boot.seq.mem_rem_uniqF" "mathcomp.boot.eqtype.eq_refl" "Corelib.ssr.ssrbool.in_simpl" "mathcomp.boot.seq.mem_rem_uniq".
Elpi boot_pass2 "mathcomp.boot.seq.count_rem" "mathcomp.boot.ssrnat.addKn" "mathcomp.boot.seq.permP" "mathcomp.boot.seq.perm_to_rem" "mathcomp.boot.seq.rem_id" "mathcomp.boot.ssrnat.subn0".
Elpi boot_pass2 "mathcomp.boot.seq.count_mem_rem" "mathcomp.boot.seq.count_memPn" "mathcomp.boot.seq.count_rem" "mathcomp.boot.eqtype.eqP".
Elpi boot_pass2 "mathcomp.boot.seq.behead_map".
Elpi boot_pass2 "mathcomp.boot.seq.map_rcons" "mathcomp.boot.seq.cats1" "mathcomp.boot.seq.map_cat".
Elpi boot_pass2 "mathcomp.boot.seq.all_mapT" "mathcomp.boot.seq.allT" "mathcomp.boot.seq.all_map" "Corelib.ssr.ssrbool.is_true_true".
Elpi boot_pass2 "mathcomp.boot.seq.map_rot" "mathcomp.boot.seq.map_cat" "mathcomp.boot.seq.map_drop" "mathcomp.boot.seq.map_take".
Elpi boot_pass2 "mathcomp.boot.seq.map_rotr" "Corelib.ssr.ssrfun.canRL" "mathcomp.boot.seq.map_rot" "mathcomp.boot.seq.rotK" "mathcomp.boot.seq.rotrK".
Elpi boot_pass2 "mathcomp.boot.seq.onth_nth" "mathcomp.boot.seq.odflt_onth".
Elpi boot_pass2 "mathcomp.boot.seq.onth0n".
Elpi boot_pass2 "mathcomp.boot.seq.onth1P".
Elpi boot_pass2 "mathcomp.boot.seq.onthNE" "mathcomp.boot.ssrnat.leqNgt" "mathcomp.boot.seq.onthTE".
Elpi boot_pass2 "mathcomp.boot.seq.onth_default" "mathcomp.boot.seq.onthNE".
Elpi boot_pass2 "mathcomp.boot.seq.onth_nseq" "mathcomp.boot.seq.map_nseq" "mathcomp.boot.seq.nth_nseq" "mathcomp.boot.seq.onthE".
Elpi boot_pass2 "mathcomp.boot.seq.eq_onthP" "Corelib.ssr.ssrfun.Some_inj" "Corelib.ssr.ssrbool.andP" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.seq.eq_from_nth" "mathcomp.boot.ssrnat.eqn_leq" "mathcomp.boot.ssrnat.geq_max" "mathcomp.boot.seq.inj_map" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.ssrnat.leqnn" "mathcomp.boot.seq.onthE" "mathcomp.boot.seq.onthNE" "mathcomp.boot.seq.onth_default" "mathcomp.boot.seq.size_map".
Elpi boot_pass2 "mathcomp.boot.seq.eq_from_onth" "mathcomp.boot.seq.all_iffP" "mathcomp.boot.seq.eq_onthP".
Elpi boot_pass2 "mathcomp.boot.seq.eq_from_onth_le" "mathcomp.boot.seq.all_iffP" "mathcomp.boot.seq.eq_onthP".
Elpi boot_pass2 "mathcomp.boot.seq.leq_count_subseq" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.seq.leq_count_mask" "mathcomp.boot.seq.subseqP".
Elpi boot_pass2 "mathcomp.boot.seq.count_subseqP" "mathcomp.boot.seq.count_maskP" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.seq.mask_subseq" "mathcomp.boot.seq.subseqP".
Elpi boot_pass2 "mathcomp.boot.seq.filter_subseq" "mathcomp.boot.seq.filter_mask" "mathcomp.boot.seq.size_map" "mathcomp.boot.seq.subseqP".
Elpi boot_pass2 "mathcomp.boot.seq.uniq_subseq_pivot" "Corelib.ssr.ssrbool.andP" "mathcomp.boot.seq.cat_subseq" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.eqtype.eq_refl" "mathcomp.boot.seq.filter_cat" "mathcomp.boot.seq.filter_subseq" "Corelib.ssr.ssrbool.idP" "mathcomp.boot.seq.in_cons" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.seq.mem_cat" "Corelib.ssr.ssrbool.orbT" "mathcomp.boot.seq.subseq_uniq" "mathcomp.boot.seq.subseq_uniqP" "mathcomp.boot.seq.uniq_eqseq_pivotl".
Elpi boot_pass2 "mathcomp.boot.seq.map_subseq" "mathcomp.boot.seq.map_mask" "mathcomp.boot.seq.size_map" "mathcomp.boot.seq.subseqP".
Elpi boot_pass2 "mathcomp.boot.seq.perm_map" "mathcomp.boot.seq.count_map" "mathcomp.boot.seq.permP".
Elpi boot_pass2 "mathcomp.boot.seq.sub_map" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.seq.mapP" "mathcomp.boot.seq.map_f".
Elpi boot_pass2 "mathcomp.boot.seq.eq_mem_map" "Corelib.ssr.ssrbool.idP" "mathcomp.boot.seq.sub_map".
Elpi boot_pass2 "mathcomp.boot.seq.mem_map" "Corelib.ssr.ssrbool.idP" "mathcomp.boot.seq.mapP".
Elpi boot_pass2 "mathcomp.boot.seq.perm_map_inj" "mathcomp.boot.seq.allP" "mathcomp.boot.seq.count_map" "mathcomp.boot.seq.eq_count" "mathcomp.boot.eqtype.eq_refl" "Corelib.ssr.ssrbool.inPhantom" "mathcomp.boot.eqtype.inj_eq" "mathcomp.boot.seq.permP".
Elpi boot_pass2 "mathcomp.boot.seq.map_id_in" "mathcomp.boot.seq.eq_in_map" "Corelib.ssr.ssrbool.inPhantom" "mathcomp.boot.seq.map_id".
Elpi boot_pass2 "mathcomp.boot.seq.can2_mem_pmap" "mathcomp.boot.seq.mem_filter" "mathcomp.boot.seq.mem_map" "Corelib.ssr.ssrfun.pcan_inj" "mathcomp.boot.seq.pmap_filter".
Elpi boot_pass2 "mathcomp.boot.seq.pmap_uniq" "mathcomp.boot.seq.filter_uniq" "mathcomp.boot.seq.map_uniq" "mathcomp.boot.seq.pmap_filter".
Elpi boot_pass2 "mathcomp.boot.seq.perm_pmap" "Corelib.ssr.ssrfun.Some_inj" "mathcomp.boot.seq.perm_filter" "mathcomp.boot.seq.perm_map" "mathcomp.boot.seq.perm_map_inj" "mathcomp.boot.seq.pmapS_filter".
Elpi boot_pass2 "mathcomp.boot.seq.size_pmap_sub" "mathcomp.boot.seq.eq_count" "mathcomp.boot.eqtype.isSome_insub" "mathcomp.boot.seq.size_pmap".
Elpi boot_pass2 "mathcomp.boot.seq.pmap_sub_uniq" "mathcomp.boot.eqtype.insubK" "mathcomp.boot.seq.pmap_uniq".
Elpi boot_pass2 "mathcomp.boot.seq.nth_iota" "mathcomp.boot.ssrnat.addSnnS" "mathcomp.boot.seq.iotaD" "mathcomp.boot.ssrnat.ltnn" "mathcomp.boot.seq.nth_cat" "mathcomp.boot.seq.size_iota" "mathcomp.boot.ssrnat.subnKC" "mathcomp.boot.ssrnat.subnn".
Elpi boot_pass2 "mathcomp.boot.seq.size_mkseq" "mathcomp.boot.seq.size_iota" "mathcomp.boot.seq.size_map".
Elpi boot_pass2 "mathcomp.boot.seq.mkseqS" "mathcomp.boot.ssrnat.add0n" "mathcomp.boot.ssrnat.addn1" "mathcomp.boot.seq.cats1" "mathcomp.boot.seq.iotaD" "mathcomp.boot.seq.map_cat".
Elpi boot_pass2 "mathcomp.boot.seq.nth_mkseq" "mathcomp.boot.seq.nth_iota" "mathcomp.boot.seq.nth_map" "mathcomp.boot.seq.size_iota".
Elpi boot_pass2 "mathcomp.boot.seq.mkseq_nth" "mathcomp.boot.seq.eq_from_nth" "mathcomp.boot.seq.nth_mkseq" "mathcomp.boot.seq.size_mkseq".
Elpi boot_pass2 "mathcomp.boot.seq.map_nth_iota0" "mathcomp.boot.seq.map_take" "mathcomp.boot.ssrnat.minn_idPl" "mathcomp.boot.seq.mkseq_nth" "mathcomp.boot.seq.take_iota".
Elpi boot_pass2 "mathcomp.boot.seq.mkseq_uniq" "mathcomp.boot.seq.iota_uniq" "mathcomp.boot.seq.map_inj_uniq".
Elpi boot_pass2 "mathcomp.boot.seq.sumn_nseq" "mathcomp.boot.ssrnat.addn0" "mathcomp.boot.seq.sumn_ncons".
Elpi boot_pass2 "mathcomp.boot.seq.sumn_rcons" "mathcomp.boot.ssrnat.addn0" "mathcomp.boot.seq.cats1" "mathcomp.boot.seq.sumn_cat".
Elpi boot_pass2 "mathcomp.boot.seq.perm_sumn" "mathcomp.boot.ssrnat.addnCA" "mathcomp.boot.seq.catCA_perm_subst" "mathcomp.boot.seq.sumn_cat".
Elpi boot_pass2 "mathcomp.boot.seq.sumn_rot" "mathcomp.boot.seq.perm_refl" "mathcomp.boot.seq.perm_rot" "mathcomp.boot.seq.perm_sumn".
Elpi boot_pass2 "mathcomp.boot.seq.sumn_rev" "mathcomp.boot.seq.perm_refl" "mathcomp.boot.seq.perm_rev" "mathcomp.boot.seq.perm_sumn".
Elpi boot_pass2 "mathcomp.boot.seq.sumn_set_nth" "mathcomp.boot.ssrnat.addn0" "mathcomp.boot.ssrnat.addnA" "mathcomp.boot.ssrnat.addnAC" "mathcomp.boot.ssrnat.addnK" "mathcomp.boot.seq.cat_take_drop" "mathcomp.boot.seq.drop_nth" "mathcomp.boot.eqtype.eqP" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.ssrnat.ltnW" "mathcomp.boot.ssrnat.muln0" "mathcomp.boot.ssrnat.muln1" "mathcomp.boot.seq.set_nthE" "mathcomp.boot.ssrnat.subn0" "mathcomp.boot.ssrnat.subn_eq0" "mathcomp.boot.seq.sumn_cat" "mathcomp.boot.seq.sumn_ncons".
Elpi boot_pass2 "mathcomp.boot.seq.sumn_set_nth_ltn" "mathcomp.boot.ssrnat.addn0" "mathcomp.boot.eqtype.eqP" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.ssrnat.ltnW" "mathcomp.boot.ssrnat.muln0" "mathcomp.boot.ssrnat.muln1" "mathcomp.boot.ssrnat.subn_eq0" "mathcomp.boot.seq.sumn_set_nth".
Elpi boot_pass2 "mathcomp.boot.seq.sumn_set_nth0" "mathcomp.boot.ssrnat.addn0" "mathcomp.boot.ssrnat.mul0n" "mathcomp.boot.ssrnat.muln1" "mathcomp.boot.seq.nth_default" "mathcomp.boot.seq.sumn_set_nth".
Elpi boot_pass2 "mathcomp.boot.seq.foldl_rev" "mathcomp.boot.seq.cats1" "mathcomp.boot.seq.foldr_cat" "mathcomp.boot.seq.rev_rcons".
Elpi boot_pass2 "mathcomp.boot.seq.foldl_cat" "mathcomp.boot.seq.foldl_rev" "mathcomp.boot.seq.foldr_cat" "mathcomp.boot.seq.revK" "mathcomp.boot.seq.rev_cat".
Elpi boot_pass2 "mathcomp.boot.seq.scanl_rcons" "mathcomp.boot.seq.cats1" "mathcomp.boot.seq.foldl_cat" "mathcomp.boot.seq.scanl_cat".
Elpi boot_pass2 "mathcomp.boot.seq.nth_scanl" "mathcomp.boot.seq.nth_cons_scanl".
Elpi boot_pass2 "mathcomp.boot.seq.zip_cat".
Elpi boot_pass2 "mathcomp.boot.seq.zip_rcons" "mathcomp.boot.seq.cats1" "mathcomp.boot.seq.zip_cat".
Elpi boot_pass2 "mathcomp.boot.seq.rev_zip" "mathcomp.boot.seq.rev_cons" "mathcomp.boot.seq.size_rev" "mathcomp.boot.seq.zip_rcons".
Elpi boot_pass2 "mathcomp.boot.seq.zip_uniql" "Corelib.ssr.ssrbool.contraTT" "mathcomp.boot.ssrnat.geq_minl" "Corelib.ssr.ssrbool.ifT" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.ssrnat.leq_trans" "mathcomp.boot.ssrnat.ltn_trans" "mathcomp.boot.seq.nth_zip_cond" "mathcomp.boot.seq.size_zip" "mathcomp.boot.seq.uniqPn".
Elpi boot_pass2 "mathcomp.boot.seq.zip_uniqr" "Corelib.ssr.ssrbool.contraTT" "mathcomp.boot.ssrnat.geq_minr" "Corelib.ssr.ssrbool.ifT" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.ssrnat.leq_trans" "mathcomp.boot.ssrnat.ltn_trans" "mathcomp.boot.seq.nth_zip_cond" "mathcomp.boot.seq.size_zip" "mathcomp.boot.seq.uniqPn".
Elpi boot_pass2 "mathcomp.boot.seq.perm_zip1" "Corelib.ssr.ssrfun.congr1" "mathcomp.boot.ssrnat.leqnn" "mathcomp.boot.ssrnat.minnn" "mathcomp.boot.seq.perm_iotaP" "mathcomp.boot.seq.perm_nilP" "mathcomp.boot.seq.size_zip" "mathcomp.boot.seq.unzip1_map_nth_zip" "mathcomp.boot.seq.unzip1_zip".
Elpi boot_pass2 "mathcomp.boot.seq.perm_zip2" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.seq.perm_zip1" "mathcomp.boot.seq.perm_zip_sym".
Elpi boot_pass2 "mathcomp.boot.seq.eq_map_all" "mathcomp.boot.seq.all2E" "mathcomp.boot.eqtype.eq_refl" "mathcomp.boot.seq.eqseq_all" "mathcomp.boot.seq.size_map" "mathcomp.boot.seq.zip_map".
Elpi boot_pass2 "mathcomp.boot.seq.flatten_rcons" "mathcomp.boot.seq.cats0" "mathcomp.boot.seq.cats1" "mathcomp.boot.seq.flatten_cat".
Elpi boot_pass2 "mathcomp.boot.seq.nth_shape" "mathcomp.boot.seq.nth_default" "mathcomp.boot.seq.nth_map" "mathcomp.boot.seq.size_map".
Elpi boot_pass2 "mathcomp.boot.seq.eq_from_flatten_shape" "mathcomp.boot.seq.flattenK".
Elpi boot_pass2 "mathcomp.boot.seq.rev_reshape" "Corelib.ssr.ssrunder.Under_rel.Under_rel_from_rel" "Corelib.ssr.ssrfun.canLR" "Corelib.ssr.ssrclasses.eq_Reflexive" "mathcomp.boot.seq.eq_from_flatten_shape" "mathcomp.boot.seq.eq_map" "mathcomp.boot.ssrnat.leqnn" "mathcomp.boot.seq.map_comp" "mathcomp.boot.seq.reshapeKl" "mathcomp.boot.seq.reshapeKr" "mathcomp.boot.seq.revK" "mathcomp.boot.seq.rev_flatten" "mathcomp.boot.seq.shape_rev" "mathcomp.boot.seq.size_rev" "mathcomp.boot.seq.sumn_rev" "Corelib.ssr.ssrunder.Under_rel.under_rel_done".
Elpi boot_pass2 "mathcomp.boot.seq.reshape_rcons" "mathcomp.boot.ssrnat.addnK" "Corelib.ssr.ssrfun.can_inj" "mathcomp.boot.seq.drop_rev" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.ssrnat.leq_addr" "mathcomp.boot.seq.revK" "mathcomp.boot.seq.rev_rcons" "mathcomp.boot.seq.rev_reshape" "mathcomp.boot.seq.size_takel" "mathcomp.boot.seq.sumn_rcons" "mathcomp.boot.seq.take_rev".
Elpi boot_pass2 "mathcomp.boot.seq.flatten_indexP" "mathcomp.boot.seq.cat_take_drop" "mathcomp.boot.seq.drop_nth" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.ssrnat.ltn_add2l" "mathcomp.boot.ssrnat.ltn_addr" "mathcomp.boot.seq.nth_default" "mathcomp.boot.seq.sumn_cat".
Elpi boot_pass2 "mathcomp.boot.seq.perm_flatten" "mathcomp.boot.ssrnat.addnCA" "mathcomp.boot.seq.catCA_perm_subst" "mathcomp.boot.seq.count_cat" "mathcomp.boot.seq.flatten_cat" "mathcomp.boot.seq.permP".
Elpi boot_pass2 "mathcomp.boot.seq.prefix_refl" "mathcomp.boot.eqtype.eq_refl" "mathcomp.boot.seq.prefixE" "mathcomp.boot.seq.take_size".
Elpi boot_pass2 "mathcomp.boot.seq.prefix0s" "Corelib.ssr.ssrbool.is_true_true".
Elpi boot_pass2 "mathcomp.boot.seq.prefix_prefix" "mathcomp.boot.seq.cats0" "mathcomp.boot.eqtype.eq_refl" "mathcomp.boot.ssrnat.ltnn" "mathcomp.boot.seq.prefixE" "mathcomp.boot.ssrnat.subnn" "mathcomp.boot.seq.take0" "mathcomp.boot.seq.take_cat".
Elpi boot_pass2 "mathcomp.boot.seq.prefix_trans" "mathcomp.boot.seq.catA" "mathcomp.boot.seq.prefixP" "mathcomp.boot.seq.prefix_prefix".
Elpi boot_pass2 "mathcomp.boot.seq.prefixs1".
Elpi boot_pass2 "mathcomp.boot.seq.catl_prefix" "mathcomp.boot.seq.catA" "mathcomp.boot.seq.prefixP" "mathcomp.boot.seq.prefix_prefix".
Elpi boot_pass2 "mathcomp.boot.seq.prefix_catl" "mathcomp.boot.seq.catA" "mathcomp.boot.seq.prefixP" "mathcomp.boot.seq.prefix_prefix".
Elpi boot_pass2 "mathcomp.boot.seq.suffixE" "mathcomp.boot.eqtype.can_eq" "mathcomp.boot.seq.prefixE" "mathcomp.boot.seq.revK" "mathcomp.boot.seq.size_rev" "mathcomp.boot.seq.take_rev".
Elpi boot_pass2 "mathcomp.boot.seq.suffix_rev" "mathcomp.boot.seq.prefix_rev" "mathcomp.boot.seq.revK".
Elpi boot_pass2 "mathcomp.boot.seq.suffix_suffix" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.seq.prefix_prefix" "mathcomp.boot.seq.rev_cat".
Elpi boot_pass2 "mathcomp.boot.seq.suffix_trans" "mathcomp.boot.seq.catA" "mathcomp.boot.seq.suffixP" "mathcomp.boot.seq.suffix_suffix".
Elpi boot_pass2 "mathcomp.boot.seq.suffix_rcons" "mathcomp.boot.seq.prefix_cons" "mathcomp.boot.seq.rev_rcons".
Elpi boot_pass2 "mathcomp.boot.seq.suffix_catl" "mathcomp.boot.eqtype.can_eq" "mathcomp.boot.seq.prefix_catr" "mathcomp.boot.seq.revK" "mathcomp.boot.seq.rev_cat" "mathcomp.boot.seq.size_rev".
Elpi boot_pass2 "mathcomp.boot.seq.suffix_catr" "mathcomp.boot.seq.catA" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.seq.suffixP" "mathcomp.boot.seq.suffix_suffix".
Elpi boot_pass2 "mathcomp.boot.seq.catl_suffix" "mathcomp.boot.seq.catA" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.seq.suffixP" "mathcomp.boot.seq.suffix_suffix".
Elpi boot_pass2 "mathcomp.boot.seq.suffix_cons" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.seq.prefix_rcons" "mathcomp.boot.seq.rev_cons".
Elpi boot_pass2 "mathcomp.boot.seq.infix0s" "Corelib.ssr.ssrbool.is_true_true".
Elpi boot_pass2 "mathcomp.boot.seq.infix_indexss" "mathcomp.boot.eqtype.eq_refl" "mathcomp.boot.seq.prefix_refl".
Elpi boot_pass2 "mathcomp.boot.seq.infix_index0s".
Elpi boot_pass2 "mathcomp.boot.seq.infix_indexs0".
Elpi boot_pass2 "mathcomp.boot.seq.infix_refl" "mathcomp.boot.seq.drop0" "mathcomp.boot.eqtype.eq_refl" "mathcomp.boot.seq.infixE" "mathcomp.boot.seq.infix_indexss" "mathcomp.boot.seq.take_size".
Elpi boot_pass2 "mathcomp.boot.seq.infix_rev" "mathcomp.boot.seq.catA" "Corelib.ssr.ssrbool.idP" "mathcomp.boot.seq.infixP" "mathcomp.boot.seq.infix_infix" "mathcomp.boot.seq.revK" "mathcomp.boot.seq.rev_cat".
Elpi boot_pass2 "mathcomp.boot.seq.infix_trans" "mathcomp.boot.seq.catA" "mathcomp.boot.seq.infixP".
Elpi boot_pass2 "mathcomp.boot.seq.infix_rconsl" "mathcomp.boot.seq.infix_consl" "mathcomp.boot.seq.infix_rev" "mathcomp.boot.seq.prefix_rev" "mathcomp.boot.seq.rev_rcons".
Elpi boot_pass2 "mathcomp.boot.seq.infixs1" "mathcomp.boot.seq.infix_consl" "Corelib.ssr.ssrbool.orbA" "Corelib.ssr.ssrbool.orbC" "Corelib.ssr.ssrbool.orbb" "mathcomp.boot.seq.prefixs1".
Elpi boot_pass2 "mathcomp.boot.seq.catr_infix" "mathcomp.boot.seq.catl_infix" "mathcomp.boot.seq.infix_rev" "mathcomp.boot.seq.rev_cat".
Elpi boot_pass2 "mathcomp.boot.seq.cons2_infix" "mathcomp.boot.seq.cat1s" "mathcomp.boot.seq.catl_infix" "mathcomp.boot.eqtype.eq_refl" "Corelib.ssr.ssrbool.orP" "mathcomp.boot.seq.prefixW".
Elpi boot_pass2 "mathcomp.boot.seq.rcons2_infix" "mathcomp.boot.seq.cons2_infix" "mathcomp.boot.seq.infix_rev" "mathcomp.boot.seq.rev_rcons".
Elpi boot_pass2 "mathcomp.boot.seq.catl2_infix" "mathcomp.boot.seq.catr2_infix" "mathcomp.boot.seq.infix_rev" "mathcomp.boot.seq.rev_cat".
Elpi boot_pass2 "mathcomp.boot.seq.infix_catr" "mathcomp.boot.seq.catA" "mathcomp.boot.seq.cats0" "mathcomp.boot.seq.infixP" "mathcomp.boot.seq.infix_catl" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.seq.prefix_infix".
Elpi boot_pass2 "mathcomp.boot.seq.infixW" "mathcomp.boot.seq.infixP" "mathcomp.boot.seq.prefix_subseq" "mathcomp.boot.seq.subseq_trans" "mathcomp.boot.seq.suffix_subseq".
Elpi boot_pass2 "mathcomp.boot.seq.prefix_drop_gt0" "mathcomp.boot.seq.drop0" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.ssrnat.ltnn" "mathcomp.boot.seq.prefix_refl".
Elpi boot_pass2 "mathcomp.boot.seq.consl_infix" "mathcomp.boot.seq.cat1s" "mathcomp.boot.seq.catl_infix".
Elpi boot_pass2 "mathcomp.boot.seq.prefix_index".
Elpi boot_pass2 "mathcomp.boot.seq.eq_allpairs" "Corelib.ssr.ssrunder.Under_rel.Under_rel_from_rel" "Corelib.ssr.ssrclasses.eq_Reflexive" "mathcomp.boot.seq.eq_map" "Corelib.ssr.ssrunder.Under_rel.under_rel_done".
Elpi boot_pass2 "mathcomp.boot.seq.eq_allpairsr" "Corelib.ssr.ssrunder.Under_rel.Under_rel_from_rel" "Corelib.ssr.ssrclasses.eq_Reflexive" "mathcomp.boot.seq.eq_map" "Corelib.ssr.ssrunder.Under_rel.under_rel_done".
Elpi boot_pass2 "mathcomp.boot.seq.allpairs_rcons" "mathcomp.boot.seq.allpairs1l" "mathcomp.boot.seq.allpairs_cat" "mathcomp.boot.seq.cats1".
Elpi boot_pass2 "mathcomp.boot.seq.allpairs_mapr" "Corelib.ssr.ssrunder.Under_rel.Under_rel_from_rel" "Corelib.ssr.ssrclasses.eq_Reflexive" "mathcomp.boot.seq.eq_map" "mathcomp.boot.seq.map_comp" "Corelib.ssr.ssrunder.Under_rel.under_rel_done".
Elpi boot_pass2 "mathcomp.boot.seq.map_allpairs" "mathcomp.boot.seq.allpairs_mapl" "mathcomp.boot.seq.allpairs_mapr" "mathcomp.boot.seq.map_flatten".
Elpi boot_pass2 "mathcomp.boot.seq.allpairs_f_dep" "mathcomp.boot.seq.allpairsPdep".
Elpi boot_pass2 "mathcomp.boot.seq.eq_in_allpairs_dep" "mathcomp.boot.seq.eq_from_flatten_shape" "mathcomp.boot.seq.eq_in_map" "mathcomp.boot.seq.eq_map" "Corelib.ssr.ssrbool.inPhantom" "mathcomp.boot.seq.map_comp" "mathcomp.boot.seq.size_map".
Elpi boot_pass2 "mathcomp.boot.seq.mem_allpairs_dep" "mathcomp.boot.seq.allpairsPdep" "Corelib.ssr.ssrbool.inPhantom".
Elpi boot_pass2 "mathcomp.boot.seq.perm_allpairs_consr" "mathcomp.boot.seq.allpairs1r" "mathcomp.boot.seq.permPl" "mathcomp.boot.seq.perm_allpairs_catr" "mathcomp.boot.seq.perm_refl".
Elpi boot_pass2 "mathcomp.boot.seq.allpairs_rconsr" "mathcomp.boot.seq.allpairs1r" "mathcomp.boot.seq.cats1" "mathcomp.boot.seq.eq_allpairsr" "mathcomp.boot.seq.permPl" "mathcomp.boot.seq.perm_allpairs_catr" "mathcomp.boot.seq.perm_refl".
Elpi boot_pass2 "mathcomp.boot.seq.eq_in_allpairs" "mathcomp.boot.seq.eq_in_allpairs_dep" "Corelib.ssr.ssrbool.inPhantom".
Elpi boot_pass2 "mathcomp.boot.seq.allpairs_uniq" "mathcomp.boot.seq.allpairs_uniq_dep" "Corelib.ssr.ssrbool.in2W" "Corelib.ssr.ssrbool.inPhantom" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.seq.map_allpairs" "mathcomp.boot.seq.map_inj_in_uniq".
Elpi boot_pass2 "mathcomp.boot.seq.allrel0l" "Corelib.ssr.ssrbool.is_true_true".
Elpi boot_pass2 "mathcomp.boot.seq.allrel_cons2" "mathcomp.boot.seq.allrel_consr" "Corelib.ssr.ssrbool.andbA".
Elpi boot_pass2 "mathcomp.boot.seq.allrel1r" "mathcomp.boot.seq.allrel0r" "mathcomp.boot.seq.allrel_consr" "Corelib.ssr.ssrbool.andbT".
Elpi boot_pass2 "mathcomp.boot.seq.allrel_filterl" "mathcomp.boot.seq.allrel_maskl" "mathcomp.boot.seq.filter_mask".
Elpi boot_pass2 "mathcomp.boot.seq.allrel_filterr" "mathcomp.boot.seq.allrel_maskr" "mathcomp.boot.seq.filter_mask".
Elpi boot_pass2 "mathcomp.boot.seq.eq_in_allrel" "Corelib.ssr.ssrbool.idP" "Corelib.ssr.ssrbool.inPhantom" "mathcomp.boot.seq.sub_in_allrel".
Elpi boot_pass2 "mathcomp.boot.seq.allrel_mapr" "mathcomp.boot.seq.allrelC" "mathcomp.boot.seq.allrel_mapl".
Elpi boot_pass2 "mathcomp.boot.seq.allrel_relI" "mathcomp.boot.seq.all_predI" "mathcomp.boot.seq.eq_all".
Elpi boot_pass2 "mathcomp.boot.seq.allrel_revr" "mathcomp.boot.seq.allrelC" "mathcomp.boot.seq.allrel_revl".
Elpi boot_pass2 "mathcomp.boot.seq.eq_allrel_memr" "mathcomp.boot.seq.allrelC" "mathcomp.boot.seq.eq_allrel_meml".
Elpi boot_pass2 "mathcomp.boot.seq.eq_allrel_mem2" "mathcomp.boot.seq.eq_allrel_meml" "mathcomp.boot.seq.eq_allrel_memr".
Elpi boot_pass2 "mathcomp.boot.seq.all2rel2".
Elpi boot_pass2 "mathcomp.boot.seq.pairwise_rcons" "mathcomp.boot.seq.allrel1r" "Corelib.ssr.ssrbool.andbT" "mathcomp.boot.seq.cats1" "mathcomp.boot.seq.pairwise_cat".
Elpi boot_pass2 "mathcomp.boot.seq.pairwise_filter" "mathcomp.boot.seq.filter_mask" "mathcomp.boot.seq.pairwise_mask".
Elpi boot_pass2 "mathcomp.boot.seq.eq_in_pairwise" "Corelib.ssr.ssrbool.idP" "Corelib.ssr.ssrbool.inPhantom" "mathcomp.boot.seq.sub_in_pairwise".
Elpi boot_pass2 "mathcomp.boot.seq.subseq_pairwise" "mathcomp.boot.seq.pairwise_mask" "mathcomp.boot.seq.subseqP".
Elpi boot_pass2 "mathcomp.boot.seq.pairwise_uniq" "mathcomp.boot.eqtype.contraTneq" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.seq.sub_pairwise" "mathcomp.boot.seq.uniq_pairwise".
Elpi boot_pass2 "mathcomp.boot.seq.pairwise_trans" "mathcomp.boot.eqtype.eqP" "Corelib.ssr.ssrbool.inPhantom" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.ssrnat.ltn_trans" "mathcomp.boot.seq.nthP" "mathcomp.boot.seq.pairwiseP".
Elpi boot_pass2 "mathcomp.boot.seq.size_tally_seq" "Corelib.ssr.ssrunder.Under_rel.Under_rel_from_rel" "Corelib.ssr.ssrclasses.eq_Reflexive" "mathcomp.boot.seq.eq_map" "mathcomp.boot.seq.map_comp" "mathcomp.boot.seq.size_flatten" "mathcomp.boot.seq.size_nseq" "Corelib.ssr.ssrunder.Under_rel.under_rel_done".
Elpi boot_pass2 "mathcomp.boot.seq.perm_tally" "Corelib.ssr.ssrunder.Under_rel.Under_rel_from_rel" "Corelib.ssr.ssrclasses.eq_Reflexive" "mathcomp.boot.seq.eq_map" "mathcomp.boot.seq.permP" "mathcomp.boot.seq.permPr" "mathcomp.boot.seq.perm_map" "mathcomp.boot.seq.perm_mem" "mathcomp.boot.seq.perm_trans" "mathcomp.boot.seq.perm_undup" "mathcomp.boot.seq.tallyE" "Corelib.ssr.ssrunder.Under_rel.under_rel_done".
Elpi boot_pass2 "mathcomp.boot.seq.perm_count_undup" "mathcomp.boot.seq.map_comp" "mathcomp.boot.seq.permPr" "mathcomp.boot.seq.perm_refl" "mathcomp.boot.seq.perm_tally_seq" "mathcomp.boot.seq.tallyE" "mathcomp.boot.seq.tallyK".
Elpi boot_pass2 "mathcomp.boot.seq.permsP_subproof" "Corelib.ssr.ssrbool.andP" "mathcomp.boot.eqtype.eq_refl" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.seq.perm_size" "mathcomp.boot.seq.tallyK" "mathcomp.boot.seq.tallyP".
Elpi boot_pass2 "mathcomp.boot.seq.permutationsE" "mathcomp.boot.seq.allpairsPdep" "mathcomp.boot.seq.allpairs_uniq_dep" "mathcomp.boot.seq.cons_permsE_subproof" "Corelib.ssr.ssrbool.idP" "Corelib.ssr.ssrbool.inPhantom" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.seq.mem_head" "mathcomp.boot.seq.mem_permutations" "mathcomp.boot.seq.mem_undup" "mathcomp.boot.seq.permPl" "mathcomp.boot.seq.perm_cons" "mathcomp.boot.seq.perm_mem" "mathcomp.boot.seq.perm_size" "mathcomp.boot.seq.perm_sym" "mathcomp.boot.seq.perm_to_rem" "mathcomp.boot.seq.permsP_subproof" "mathcomp.boot.seq.permutations_uniq" "mathcomp.boot.seq.undup_uniq" "mathcomp.boot.seq.uniq_perm".
Elpi boot_pass2 "mathcomp.boot.seq.permutationsErot" "mathcomp.boot.ssrnat.addn0" "mathcomp.boot.ssrnat.addn1" "mathcomp.boot.seq.allpairsPdep" "mathcomp.boot.seq.allpairs_uniq_dep" "mathcomp.boot.seq.before_find" "Corelib.ssr.ssrfun.canLR" "mathcomp.boot.seq.cat_cons" "mathcomp.boot.seq.cat_rcons" "mathcomp.boot.seq.cons_permsE_subproof" "mathcomp.boot.seq.drop_nth" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.eqtype.eq_refl" "Corelib.ssr.ssrfun.esym" "Corelib.ssr.ssrbool.idP" "Corelib.ssr.ssrbool.ifN" "Corelib.ssr.ssrbool.inPhantom" "mathcomp.boot.seq.index_cat" "mathcomp.boot.seq.index_mem" "mathcomp.boot.seq.index_size" "mathcomp.boot.seq.iota_uniq" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.ssrnat.leq_addr" "mathcomp.boot.ssrnat.leq_trans" "mathcomp.boot.ssrnat.leqnn" "mathcomp.boot.ssrnat.ltnS" "mathcomp.boot.seq.mem_head" "mathcomp.boot.seq.mem_iota" "mathcomp.boot.seq.mem_permutations" "mathcomp.boot.seq.mem_rev" "mathcomp.boot.seq.mem_rot" "mathcomp.boot.seq.nthP" "mathcomp.boot.seq.nth_index" "mathcomp.boot.seq.nth_take" "mathcomp.boot.seq.perm_cons" "mathcomp.boot.seq.perm_consP" "mathcomp.boot.seq.perm_mem" "mathcomp.boot.seq.perm_rot" "mathcomp.boot.seq.permsP_subproof" "mathcomp.boot.seq.permutations_uniq" "mathcomp.boot.seq.revK" "mathcomp.boot.seq.rev_cat" "mathcomp.boot.seq.rev_cons" "mathcomp.boot.seq.rev_rcons" "mathcomp.boot.seq.rev_rot" "mathcomp.boot.seq.rot1_cons" "mathcomp.boot.seq.rotD" "mathcomp.boot.seq.rotK" "mathcomp.boot.seq.rot_inj" "mathcomp.boot.seq.rot_rot" "mathcomp.boot.seq.rotrK" "mathcomp.boot.seq.size_rev" "mathcomp.boot.seq.size_takel" "mathcomp.boot.seq.uniq_perm".
Elpi boot_pass2 "mathcomp.boot.seq.permutations_all_uniq" "mathcomp.boot.seq.allP" "mathcomp.boot.seq.cons_permsE_subproof" "Corelib.ssr.ssrbool.inPhantom" "mathcomp.boot.seq.mem_permutations" "mathcomp.boot.seq.perm_uniq" "mathcomp.boot.seq.permsP_subproof".
Elpi boot_pass2 "mathcomp.boot.seq.perm_permutations" "mathcomp.boot.seq.cons_permsE_subproof" "mathcomp.boot.seq.mem_permutations" "mathcomp.boot.seq.permPr" "mathcomp.boot.seq.permsP_subproof" "mathcomp.boot.seq.permutations_uniq" "mathcomp.boot.seq.uniq_perm".
