From Meson Require Import MesonFO.
From mathcomp Require Import all_boot.
Lemma mathcomp_boot_seq_cat0s_alone : ltac:(let t := type of @mathcomp.boot.seq.cat0s in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.cat0s alone". Abort.
Print Assumptions mathcomp_boot_seq_cat0s_alone.
Lemma mathcomp_boot_seq_cat1s_alone : ltac:(let t := type of @mathcomp.boot.seq.cat1s in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.cat1s alone". Abort.
Print Assumptions mathcomp_boot_seq_cat1s_alone.
Lemma mathcomp_boot_seq_cat_cons_alone : ltac:(let t := type of @mathcomp.boot.seq.cat_cons in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.cat_cons alone". Abort.
Print Assumptions mathcomp_boot_seq_cat_cons_alone.
Lemma mathcomp_boot_seq_rcons_cons_alone : ltac:(let t := type of @mathcomp.boot.seq.rcons_cons in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.rcons_cons alone". Abort.
Print Assumptions mathcomp_boot_seq_rcons_cons_alone.
Lemma mathcomp_boot_seq_last_cons_alone : ltac:(let t := type of @mathcomp.boot.seq.last_cons in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.last_cons alone". Abort.
Print Assumptions mathcomp_boot_seq_last_cons_alone.
Lemma mathcomp_boot_seq_last_rcons_lemmas : ltac:(let t := type of @mathcomp.boot.seq.last_rcons in exact t). Proof. meson [@mathcomp.boot.seq.cats1; @mathcomp.boot.seq.last_cat]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.last_rcons lemmas". Abort.
Print Assumptions mathcomp_boot_seq_last_rcons_lemmas.
Lemma mathcomp_boot_seq_cat_rcons_lemmas : ltac:(let t := type of @mathcomp.boot.seq.cat_rcons in exact t). Proof. meson [@mathcomp.boot.seq.catA; @mathcomp.boot.seq.cats1]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.cat_rcons lemmas". Abort.
Print Assumptions mathcomp_boot_seq_cat_rcons_lemmas.
Lemma mathcomp_boot_seq_rcons_cat_lemmas : ltac:(let t := type of @mathcomp.boot.seq.rcons_cat in exact t). Proof. meson [@mathcomp.boot.seq.catA; @mathcomp.boot.seq.cats1]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.rcons_cat lemmas". Abort.
Print Assumptions mathcomp_boot_seq_rcons_cat_lemmas.
Lemma mathcomp_boot_seq_nth0_alone : ltac:(let t := type of @mathcomp.boot.seq.nth0 in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.nth0 alone". Abort.
Print Assumptions mathcomp_boot_seq_nth0_alone.
Lemma mathcomp_boot_seq_filter_id_lemmas : ltac:(let t := type of @mathcomp.boot.seq.filter_id in exact t). Proof. meson [@mathcomp.boot.seq.all_filterP; @mathcomp.boot.seq.filter_all]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.filter_id lemmas". Abort.
Print Assumptions mathcomp_boot_seq_filter_id_lemmas.
Lemma mathcomp_boot_seq_has_nil_alone : ltac:(let t := type of @mathcomp.boot.seq.has_nil in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.has_nil alone". Abort.
Print Assumptions mathcomp_boot_seq_has_nil_alone.
Lemma mathcomp_boot_seq_has_seq1_lemmas : ltac:(let t := type of @mathcomp.boot.seq.has_seq1 in exact t). Proof. meson [@Corelib.ssr.ssrbool.orbF]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.has_seq1 lemmas". Abort.
Print Assumptions mathcomp_boot_seq_has_seq1_lemmas.
Lemma mathcomp_boot_seq_has_seqb_lemmas : ltac:(let t := type of @mathcomp.boot.seq.has_seqb in exact t). Proof. meson [@mathcomp.boot.seq.has_nseq; @mathcomp.boot.ssrnat.lt0b]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.has_seqb lemmas". Abort.
Print Assumptions mathcomp_boot_seq_has_seqb_lemmas.
Lemma mathcomp_boot_seq_all_nil_alone : ltac:(let t := type of @mathcomp.boot.seq.all_nil in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.all_nil alone". Abort.
Print Assumptions mathcomp_boot_seq_all_nil_alone.
Lemma mathcomp_boot_seq_all_seq1_lemmas : ltac:(let t := type of @mathcomp.boot.seq.all_seq1 in exact t). Proof. meson [@Corelib.ssr.ssrbool.andbT]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.all_seq1 lemmas". Abort.
Print Assumptions mathcomp_boot_seq_all_seq1_lemmas.
Lemma mathcomp_boot_seq_infixs0_alone : ltac:(let t := type of @mathcomp.boot.seq.infixs0 in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.infixs0 alone". Abort.
Print Assumptions mathcomp_boot_seq_infixs0_alone.
Lemma mathcomp_boot_seq_infix_consl_alone : ltac:(let t := type of @mathcomp.boot.seq.infix_consl in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.infix_consl alone". Abort.
Print Assumptions mathcomp_boot_seq_infix_consl_alone.
Lemma mathcomp_boot_seq_prefix_infix_lemmas : ltac:(let t := type of @mathcomp.boot.seq.prefix_infix in exact t). Proof. meson [@mathcomp.boot.seq.prefixW; @mathcomp.boot.seq.prefix_prefix]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.prefix_infix lemmas". Abort.
Print Assumptions mathcomp_boot_seq_prefix_infix_lemmas.
Lemma mathcomp_boot_seq_suffix_infix_lemmas : ltac:(let t := type of @mathcomp.boot.seq.suffix_infix in exact t). Proof. meson [@mathcomp.boot.seq.cats0; @mathcomp.boot.seq.infix_infix]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.suffix_infix lemmas". Abort.
Print Assumptions mathcomp_boot_seq_suffix_infix_lemmas.
Lemma mathcomp_boot_seq_suffixW_lemmas : ltac:(let t := type of @mathcomp.boot.seq.suffixW in exact t). Proof. meson [@mathcomp.boot.seq.infix_rev; @mathcomp.boot.seq.prefixW]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.suffixW lemmas". Abort.
Print Assumptions mathcomp_boot_seq_suffixW_lemmas.
Lemma mathcomp_boot_seq_infix_revLR_lemmas : ltac:(let t := type of @mathcomp.boot.seq.infix_revLR in exact t). Proof. meson [@mathcomp.boot.seq.infix_rev; @mathcomp.boot.seq.revK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.infix_revLR lemmas". Abort.
Print Assumptions mathcomp_boot_seq_infix_revLR_lemmas.
Lemma mathcomp_boot_seq_infix_cons_lemmas : ltac:(let t := type of @mathcomp.boot.seq.infix_cons in exact t). Proof. meson [@mathcomp.boot.seq.cat1s; @Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.seq.suffix_infix]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.infix_cons lemmas". Abort.
Print Assumptions mathcomp_boot_seq_infix_cons_lemmas.
Lemma mathcomp_boot_seq_catl_infix_lemmas : ltac:(let t := type of @mathcomp.boot.seq.catl_infix in exact t). Proof. meson [@mathcomp.boot.seq.infix_trans; @mathcomp.boot.seq.suffixW; @mathcomp.boot.seq.suffix_suffix]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.catl_infix lemmas". Abort.
Print Assumptions mathcomp_boot_seq_catl_infix_lemmas.
Lemma mathcomp_boot_seq_infix_catl_lemmas : ltac:(let t := type of @mathcomp.boot.seq.infix_catl in exact t). Proof. meson [@mathcomp.boot.seq.infix_trans; @mathcomp.boot.seq.suffix_infix]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.infix_catl lemmas". Abort.
Print Assumptions mathcomp_boot_seq_infix_catl_lemmas.
Lemma mathcomp_boot_seq_prefix_infix_trans_lemmas : ltac:(let t := type of @mathcomp.boot.seq.prefix_infix_trans in exact t). Proof. meson [@mathcomp.boot.seq.infix_trans; @mathcomp.boot.seq.prefixW]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.prefix_infix_trans lemmas". Abort.
Print Assumptions mathcomp_boot_seq_prefix_infix_trans_lemmas.
Lemma mathcomp_boot_seq_suffix_infix_trans_lemmas : ltac:(let t := type of @mathcomp.boot.seq.suffix_infix_trans in exact t). Proof. meson [@mathcomp.boot.seq.infix_trans; @mathcomp.boot.seq.suffixW]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.suffix_infix_trans lemmas". Abort.
Print Assumptions mathcomp_boot_seq_suffix_infix_trans_lemmas.
Lemma mathcomp_boot_seq_infix_prefix_trans_lemmas : ltac:(let t := type of @mathcomp.boot.seq.infix_prefix_trans in exact t). Proof. meson [@mathcomp.boot.seq.infix_trans; @mathcomp.boot.seq.prefixW]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.infix_prefix_trans lemmas". Abort.
Print Assumptions mathcomp_boot_seq_infix_prefix_trans_lemmas.
Lemma mathcomp_boot_seq_infix_suffix_trans_lemmas : ltac:(let t := type of @mathcomp.boot.seq.infix_suffix_trans in exact t). Proof. meson [@mathcomp.boot.seq.infix_trans; @mathcomp.boot.seq.suffixW]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.infix_suffix_trans lemmas". Abort.
Print Assumptions mathcomp_boot_seq_infix_suffix_trans_lemmas.
Lemma mathcomp_boot_seq_prefix_suffix_trans_lemmas : ltac:(let t := type of @mathcomp.boot.seq.prefix_suffix_trans in exact t). Proof. meson [@mathcomp.boot.seq.infix_trans; @mathcomp.boot.seq.prefixW; @mathcomp.boot.seq.suffixW]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.prefix_suffix_trans lemmas". Abort.
Print Assumptions mathcomp_boot_seq_prefix_suffix_trans_lemmas.
Lemma mathcomp_boot_seq_suffix_prefix_trans_lemmas : ltac:(let t := type of @mathcomp.boot.seq.suffix_prefix_trans in exact t). Proof. meson [@mathcomp.boot.seq.infix_trans; @mathcomp.boot.seq.prefixW; @mathcomp.boot.seq.suffixW]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.suffix_prefix_trans lemmas". Abort.
Print Assumptions mathcomp_boot_seq_suffix_prefix_trans_lemmas.
Lemma mathcomp_boot_seq_mem_infix_lemmas : ltac:(let t := type of @mathcomp.boot.seq.mem_infix in exact t). Proof. meson [@mathcomp.boot.seq.infixW; @mathcomp.boot.seq.mem_subseq]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.mem_infix lemmas". Abort.
Print Assumptions mathcomp_boot_seq_mem_infix_lemmas.
Lemma mathcomp_boot_seq_prefix1s_lemmas : ltac:(let t := type of @mathcomp.boot.seq.prefix1s in exact t). Proof. meson [@mathcomp.boot.seq.infix1s; @mathcomp.boot.seq.prefixW]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.prefix1s lemmas". Abort.
Print Assumptions mathcomp_boot_seq_prefix1s_lemmas.
Lemma mathcomp_boot_seq_suffix1s_lemmas : ltac:(let t := type of @mathcomp.boot.seq.suffix1s in exact t). Proof. meson [@mathcomp.boot.seq.infix1s; @mathcomp.boot.seq.suffixW]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.suffix1s lemmas". Abort.
Print Assumptions mathcomp_boot_seq_suffix1s_lemmas.
Lemma mathcomp_boot_seq_infix_rcons_lemmas : ltac:(let t := type of @mathcomp.boot.seq.infix_rcons in exact t). Proof. meson [@mathcomp.boot.seq.cats1; @Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.seq.prefix_infix]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.infix_rcons lemmas". Abort.
Print Assumptions mathcomp_boot_seq_infix_rcons_lemmas.
Lemma mathcomp_boot_seq_infix_uniq_lemmas : ltac:(let t := type of @mathcomp.boot.seq.infix_uniq in exact t). Proof. meson [@mathcomp.boot.seq.infixW; @mathcomp.boot.seq.subseq_uniq]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.infix_uniq lemmas". Abort.
Print Assumptions mathcomp_boot_seq_infix_uniq_lemmas.
Lemma mathcomp_boot_seq_prefix_uniq_lemmas : ltac:(let t := type of @mathcomp.boot.seq.prefix_uniq in exact t). Proof. meson [@mathcomp.boot.seq.infix_uniq; @mathcomp.boot.seq.prefixW]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.prefix_uniq lemmas". Abort.
Print Assumptions mathcomp_boot_seq_prefix_uniq_lemmas.
Lemma mathcomp_boot_seq_suffix_uniq_lemmas : ltac:(let t := type of @mathcomp.boot.seq.suffix_uniq in exact t). Proof. meson [@mathcomp.boot.seq.infix_uniq; @mathcomp.boot.seq.suffixW]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.suffix_uniq lemmas". Abort.
Print Assumptions mathcomp_boot_seq_suffix_uniq_lemmas.
Lemma mathcomp_boot_seq_prefix_take_lemmas : ltac:(let t := type of @mathcomp.boot.seq.prefix_take in exact t). Proof. meson [@mathcomp.boot.seq.cat_take_drop; @mathcomp.boot.seq.prefix_prefix]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.prefix_take lemmas". Abort.
Print Assumptions mathcomp_boot_seq_prefix_take_lemmas.
Lemma mathcomp_boot_seq_suffix_drop_lemmas : ltac:(let t := type of @mathcomp.boot.seq.suffix_drop in exact t). Proof. meson [@mathcomp.boot.seq.cat_take_drop; @mathcomp.boot.seq.suffix_suffix]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.suffix_drop lemmas". Abort.
Print Assumptions mathcomp_boot_seq_suffix_drop_lemmas.
Lemma mathcomp_boot_seq_infix_take_lemmas : ltac:(let t := type of @mathcomp.boot.seq.infix_take in exact t). Proof. meson [@Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.seq.prefixW; @mathcomp.boot.seq.prefix_take]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.infix_take lemmas". Abort.
Print Assumptions mathcomp_boot_seq_infix_take_lemmas.
Lemma mathcomp_boot_seq_infix_drop_lemmas : ltac:(let t := type of @mathcomp.boot.seq.infix_drop in exact t). Proof. meson [@mathcomp.boot.seq.cat_take_drop; @mathcomp.boot.seq.suffix_infix]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.infix_drop lemmas". Abort.
Print Assumptions mathcomp_boot_seq_infix_drop_lemmas.
Lemma mathcomp_boot_seq_consr_infix_lemmas : ltac:(let t := type of @mathcomp.boot.seq.consr_infix in exact t). Proof. meson [@mathcomp.boot.seq.cat1s; @mathcomp.boot.seq.catr_infix]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.consr_infix lemmas". Abort.
Print Assumptions mathcomp_boot_seq_consr_infix_lemmas.
Lemma mathcomp_boot_seq_size_infix_lemmas : ltac:(let t := type of @mathcomp.boot.seq.size_infix in exact t). Proof. meson [@mathcomp.boot.seq.infixW; @mathcomp.boot.seq.size_subseq]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.size_infix lemmas". Abort.
Print Assumptions mathcomp_boot_seq_size_infix_lemmas.
Lemma mathcomp_boot_seq_size_prefix_lemmas : ltac:(let t := type of @mathcomp.boot.seq.size_prefix in exact t). Proof. meson [@mathcomp.boot.seq.prefixW; @mathcomp.boot.seq.size_infix]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.size_prefix lemmas". Abort.
Print Assumptions mathcomp_boot_seq_size_prefix_lemmas.
Lemma mathcomp_boot_seq_size_suffix_lemmas : ltac:(let t := type of @mathcomp.boot.seq.size_suffix in exact t). Proof. meson [@mathcomp.boot.seq.size_infix; @mathcomp.boot.seq.suffixW]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.size_suffix lemmas". Abort.
Print Assumptions mathcomp_boot_seq_size_suffix_lemmas.
Lemma mathcomp_boot_seq_allpairs0l_alone : ltac:(let t := type of @mathcomp.boot.seq.allpairs0l in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.allpairs0l alone". Abort.
Print Assumptions mathcomp_boot_seq_allpairs0l_alone.
Lemma mathcomp_boot_seq_allpairs1l_lemmas : ltac:(let t := type of @mathcomp.boot.seq.allpairs1l in exact t). Proof. meson [@mathcomp.boot.seq.cats0]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.allpairs1l lemmas". Abort.
Print Assumptions mathcomp_boot_seq_allpairs1l_lemmas.
Lemma mathcomp_boot_seq_allpairs1r_lemmas : ltac:(let t := type of @mathcomp.boot.seq.allpairs1r in exact t). Proof. meson [@mathcomp.boot.seq.flatten_map1]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.allpairs1r lemmas". Abort.
Print Assumptions mathcomp_boot_seq_allpairs1r_lemmas.
Lemma mathcomp_boot_seq_allpairs_cons_alone : ltac:(let t := type of @mathcomp.boot.seq.allpairs_cons in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.allpairs_cons alone". Abort.
Print Assumptions mathcomp_boot_seq_allpairs_cons_alone.
Lemma mathcomp_boot_seq_allpairs_cat_lemmas : ltac:(let t := type of @mathcomp.boot.seq.allpairs_cat in exact t). Proof. meson [@mathcomp.boot.seq.flatten_cat; @mathcomp.boot.seq.map_cat]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.allpairs_cat lemmas". Abort.
Print Assumptions mathcomp_boot_seq_allpairs_cat_lemmas.
Lemma mathcomp_boot_seq_allpairs_mapl_lemmas : ltac:(let t := type of @mathcomp.boot.seq.allpairs_mapl in exact t). Proof. meson [@mathcomp.boot.seq.map_comp]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.allpairs_mapl lemmas". Abort.
Print Assumptions mathcomp_boot_seq_allpairs_mapl_lemmas.
Lemma mathcomp_boot_seq_mem_allpairs_catr_lemmas : ltac:(let t := type of @mathcomp.boot.seq.mem_allpairs_catr in exact t). Proof. meson [@mathcomp.boot.seq.permPl; @mathcomp.boot.seq.perm_allpairs_catr; @mathcomp.boot.seq.perm_mem]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.mem_allpairs_catr lemmas". Abort.
Print Assumptions mathcomp_boot_seq_mem_allpairs_catr_lemmas.
Lemma mathcomp_boot_seq_mem_allpairs_consr_lemmas : ltac:(let t := type of @mathcomp.boot.seq.mem_allpairs_consr in exact t). Proof. meson [@mathcomp.boot.seq.permPl; @mathcomp.boot.seq.perm_allpairs_consr; @mathcomp.boot.seq.perm_mem]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.mem_allpairs_consr lemmas". Abort.
Print Assumptions mathcomp_boot_seq_mem_allpairs_consr_lemmas.
Lemma mathcomp_boot_seq_mem_allpairs_rconsr_lemmas : ltac:(let t := type of @mathcomp.boot.seq.mem_allpairs_rconsr in exact t). Proof. meson [@mathcomp.boot.seq.allpairs_rconsr; @mathcomp.boot.seq.permPl; @mathcomp.boot.seq.perm_mem]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.mem_allpairs_rconsr lemmas". Abort.
Print Assumptions mathcomp_boot_seq_mem_allpairs_rconsr_lemmas.
Lemma mathcomp_boot_seq_allpairs_f_lemmas : ltac:(let t := type of @mathcomp.boot.seq.allpairs_f in exact t). Proof. meson [@mathcomp.boot.seq.allpairs_f_dep]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.allpairs_f lemmas". Abort.
Print Assumptions mathcomp_boot_seq_allpairs_f_lemmas.
Lemma mathcomp_boot_seq_perm_allpairs_lemmas : ltac:(let t := type of @mathcomp.boot.seq.perm_allpairs in exact t). Proof. meson [@Corelib.ssr.ssrbool.inPhantom; @mathcomp.boot.seq.perm_allpairs_dep]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.perm_allpairs lemmas". Abort.
Print Assumptions mathcomp_boot_seq_perm_allpairs_lemmas.
Lemma mathcomp_boot_seq_mem_allpairs_lemmas : ltac:(let t := type of @mathcomp.boot.seq.mem_allpairs in exact t). Proof. meson [@Corelib.ssr.ssrbool.inPhantom; @mathcomp.boot.seq.mem_allpairs_dep]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.mem_allpairs lemmas". Abort.
Print Assumptions mathcomp_boot_seq_mem_allpairs_lemmas.
Lemma mathcomp_boot_seq_allrel_consl_alone : ltac:(let t := type of @mathcomp.boot.seq.allrel_consl in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.allrel_consl alone". Abort.
Print Assumptions mathcomp_boot_seq_allrel_consl_alone.
Lemma mathcomp_boot_seq_allrel_consr_lemmas : ltac:(let t := type of @mathcomp.boot.seq.allrel_consr in exact t). Proof. meson [@mathcomp.boot.seq.all_predI]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.allrel_consr lemmas". Abort.
Print Assumptions mathcomp_boot_seq_allrel_consr_lemmas.
Lemma mathcomp_boot_seq_allrel1l_lemmas : ltac:(let t := type of @mathcomp.boot.seq.allrel1l in exact t). Proof. meson [@Corelib.ssr.ssrbool.andbT]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.allrel1l lemmas". Abort.
Print Assumptions mathcomp_boot_seq_allrel1l_lemmas.
Lemma mathcomp_boot_seq_allrel_catl_lemmas : ltac:(let t := type of @mathcomp.boot.seq.allrel_catl in exact t). Proof. meson [@mathcomp.boot.seq.all_cat]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.allrel_catl lemmas". Abort.
Print Assumptions mathcomp_boot_seq_allrel_catl_lemmas.
Lemma mathcomp_boot_seq_sub_allrel_lemmas : ltac:(let t := type of @mathcomp.boot.seq.sub_allrel in exact t). Proof. meson [@mathcomp.boot.seq.all_predT; @Corelib.ssr.ssrbool.in2W; @Corelib.ssr.ssrbool.inPhantom; @mathcomp.boot.seq.sub_in_allrel]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.sub_allrel lemmas". Abort.
Print Assumptions mathcomp_boot_seq_sub_allrel_lemmas.
Lemma mathcomp_boot_seq_eq_allrel_lemmas : ltac:(let t := type of @mathcomp.boot.seq.eq_allrel in exact t). Proof. meson [@mathcomp.boot.seq.all_predT; @mathcomp.boot.seq.eq_in_allrel; @Corelib.ssr.ssrbool.inPhantom]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.eq_allrel lemmas". Abort.
Print Assumptions mathcomp_boot_seq_eq_allrel_lemmas.
Lemma mathcomp_boot_seq_allrel_mapl_lemmas : ltac:(let t := type of @mathcomp.boot.seq.allrel_mapl in exact t). Proof. meson [@mathcomp.boot.seq.all_map]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.allrel_mapl lemmas". Abort.
Print Assumptions mathcomp_boot_seq_allrel_mapl_lemmas.
Lemma mathcomp_boot_seq_allrel_revl_lemmas : ltac:(let t := type of @mathcomp.boot.seq.allrel_revl in exact t). Proof. meson [@mathcomp.boot.seq.all_rev]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.allrel_revl lemmas". Abort.
Print Assumptions mathcomp_boot_seq_allrel_revl_lemmas.
Lemma mathcomp_boot_seq_allrel_rev2_lemmas : ltac:(let t := type of @mathcomp.boot.seq.allrel_rev2 in exact t). Proof. meson [@mathcomp.boot.seq.allrel_revl; @mathcomp.boot.seq.allrel_revr]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.allrel_rev2 lemmas". Abort.
Print Assumptions mathcomp_boot_seq_allrel_rev2_lemmas.
Lemma mathcomp_boot_seq_eq_allrel_meml_lemmas : ltac:(let t := type of @mathcomp.boot.seq.eq_allrel_meml in exact t). Proof. meson [@mathcomp.boot.seq.eq_all_r]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.eq_allrel_meml lemmas". Abort.
Print Assumptions mathcomp_boot_seq_eq_allrel_meml_lemmas.
Lemma mathcomp_boot_seq_all2rel1_lemmas : ltac:(let t := type of @mathcomp.boot.seq.all2rel1 in exact t). Proof. meson [@Corelib.ssr.ssrbool.andbT]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.all2rel1 lemmas". Abort.
Print Assumptions mathcomp_boot_seq_all2rel1_lemmas.
Lemma mathcomp_boot_seq_pairwise_cons_alone : ltac:(let t := type of @mathcomp.boot.seq.pairwise_cons in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.pairwise_cons alone". Abort.
Print Assumptions mathcomp_boot_seq_pairwise_cons_alone.
Lemma mathcomp_boot_seq_pairwise2_lemmas : ltac:(let t := type of @mathcomp.boot.seq.pairwise2 in exact t). Proof. meson [@Corelib.ssr.ssrbool.andbT]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.pairwise2 lemmas". Abort.
Print Assumptions mathcomp_boot_seq_pairwise2_lemmas.
Lemma mathcomp_boot_seq_sub_pairwise_lemmas : ltac:(let t := type of @mathcomp.boot.seq.sub_pairwise in exact t). Proof. meson [@mathcomp.boot.seq.all_predT; @Corelib.ssr.ssrbool.in2W; @Corelib.ssr.ssrbool.inPhantom; @mathcomp.boot.seq.sub_in_pairwise]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.sub_pairwise lemmas". Abort.
Print Assumptions mathcomp_boot_seq_sub_pairwise_lemmas.
Lemma mathcomp_boot_seq_eq_pairwise_lemmas : ltac:(let t := type of @mathcomp.boot.seq.eq_pairwise in exact t). Proof. meson [@mathcomp.boot.seq.all_predT; @mathcomp.boot.seq.eq_in_pairwise; @Corelib.ssr.ssrbool.inPhantom]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.eq_pairwise lemmas". Abort.
Print Assumptions mathcomp_boot_seq_eq_pairwise_lemmas.
Lemma mathcomp_boot_seq_perm_tally_seq_lemmas : ltac:(let t := type of @mathcomp.boot.seq.perm_tally_seq in exact t). Proof. meson [@Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.seq.perm_flatten; @mathcomp.boot.seq.perm_map]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.perm_tally_seq lemmas". Abort.
Print Assumptions mathcomp_boot_seq_perm_tally_seq_lemmas.
Lemma mathcomp_boot_seq_count_nseq_lemmas : ltac:(let t := type of @mathcomp.boot.seq.count_nseq in exact t). Proof. meson [@mathcomp.boot.seq.filter_nseq; @mathcomp.boot.seq.size_filter; @mathcomp.boot.seq.size_nseq]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.count_nseq lemmas". Abort.
Print Assumptions mathcomp_boot_seq_count_nseq_lemmas.
Lemma mathcomp_boot_seq_find_pred0_alone : ltac:(let t := type of @mathcomp.boot.seq.find_pred0 in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.find_pred0 alone". Abort.
Print Assumptions mathcomp_boot_seq_find_pred0_alone.
Lemma mathcomp_boot_seq_count_predT_alone : ltac:(let t := type of @mathcomp.boot.seq.count_predT in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.count_predT alone". Abort.
Print Assumptions mathcomp_boot_seq_count_predT_alone.
Lemma mathcomp_boot_seq_count_predT_lemmas : ltac:(let t := type of @mathcomp.boot.seq.count_predT in exact t). Proof. meson [@mathcomp.boot.seq.filter_predT; @mathcomp.boot.seq.size_filter]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.count_predT lemmas". Abort.
Print Assumptions mathcomp_boot_seq_count_predT_lemmas.
Lemma mathcomp_boot_seq_count_filter_lemmas : ltac:(let t := type of @mathcomp.boot.seq.count_filter in exact t). Proof. meson [@mathcomp.boot.seq.filter_predI; @mathcomp.boot.seq.size_filter]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.count_filter lemmas". Abort.
Print Assumptions mathcomp_boot_seq_count_filter_lemmas.
Lemma mathcomp_boot_seq_has_predT_lemmas : ltac:(let t := type of @mathcomp.boot.seq.has_predT in exact t). Proof. meson [@mathcomp.boot.seq.count_predT; @mathcomp.boot.seq.has_count]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.has_predT lemmas". Abort.
Print Assumptions mathcomp_boot_seq_has_predT_lemmas.
Lemma mathcomp_boot_seq_drop_size_lemmas : ltac:(let t := type of @mathcomp.boot.seq.drop_size in exact t). Proof. meson [@mathcomp.boot.seq.drop_oversize; @mathcomp.boot.ssrnat.leqnn]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.drop_size lemmas". Abort.
Print Assumptions mathcomp_boot_seq_drop_size_lemmas.
Lemma mathcomp_boot_seq_drop_cons_alone : ltac:(let t := type of @mathcomp.boot.seq.drop_cons in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.drop_cons alone". Abort.
Print Assumptions mathcomp_boot_seq_drop_cons_alone.
Lemma mathcomp_boot_seq_take_size_lemmas : ltac:(let t := type of @mathcomp.boot.seq.take_size in exact t). Proof. meson [@mathcomp.boot.ssrnat.leqnn; @mathcomp.boot.seq.take_oversize]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.take_size lemmas". Abort.
Print Assumptions mathcomp_boot_seq_take_size_lemmas.
Lemma mathcomp_boot_seq_take_cons_alone : ltac:(let t := type of @mathcomp.boot.seq.take_cons in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.take_cons alone". Abort.
Print Assumptions mathcomp_boot_seq_take_cons_alone.
Lemma mathcomp_boot_seq_size_take_min_lemmas : ltac:(let t := type of @mathcomp.boot.seq.size_take_min in exact t). Proof. meson [@mathcomp.boot.seq.size_take]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.size_take_min lemmas". Abort.
Print Assumptions mathcomp_boot_seq_size_take_min_lemmas.
Lemma mathcomp_boot_seq_take_takel_lemmas : ltac:(let t := type of @mathcomp.boot.seq.take_takel in exact t). Proof. meson [@mathcomp.boot.ssrnat.minn_idPl; @mathcomp.boot.seq.take_min]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.take_takel lemmas". Abort.
Print Assumptions mathcomp_boot_seq_take_takel_lemmas.
Lemma mathcomp_boot_seq_take_taker_lemmas : ltac:(let t := type of @mathcomp.boot.seq.take_taker in exact t). Proof. meson [@mathcomp.boot.ssrnat.minn_idPr; @mathcomp.boot.seq.take_min]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.take_taker lemmas". Abort.
Print Assumptions mathcomp_boot_seq_take_taker_lemmas.
Lemma mathcomp_boot_seq_takeC_lemmas : ltac:(let t := type of @mathcomp.boot.seq.takeC in exact t). Proof. meson [@mathcomp.boot.ssrnat.minnC; @mathcomp.boot.seq.take_min]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.takeC lemmas". Abort.
Print Assumptions mathcomp_boot_seq_takeC_lemmas.
Lemma mathcomp_boot_seq_rot_size_lemmas : ltac:(let t := type of @mathcomp.boot.seq.rot_size in exact t). Proof. meson [@mathcomp.boot.ssrnat.leqnn; @mathcomp.boot.seq.rot_oversize]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.rot_size lemmas". Abort.
Print Assumptions mathcomp_boot_seq_rot_size_lemmas.
Lemma mathcomp_boot_seq_rot_inj_lemmas : ltac:(let t := type of @mathcomp.boot.seq.rot_inj in exact t). Proof. meson [@Corelib.ssr.ssrfun.can_inj; @mathcomp.boot.seq.rotK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.rot_inj lemmas". Abort.
Print Assumptions mathcomp_boot_seq_rot_inj_lemmas.
Lemma mathcomp_boot_seq_rev_cons_lemmas : ltac:(let t := type of @mathcomp.boot.seq.rev_cons in exact t). Proof. meson [@mathcomp.boot.seq.catrevE; @mathcomp.boot.seq.cats1]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.rev_cons lemmas". Abort.
Print Assumptions mathcomp_boot_seq_rev_cons_lemmas.
Lemma mathcomp_boot_seq_rev_rcons_lemmas : ltac:(let t := type of @mathcomp.boot.seq.rev_rcons in exact t). Proof. meson [@mathcomp.boot.seq.cats1; @mathcomp.boot.seq.rev_cat]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.rev_rcons lemmas". Abort.
Print Assumptions mathcomp_boot_seq_rev_rcons_lemmas.
Lemma mathcomp_boot_seq_all_iffP_lemmas : ltac:(let t := type of @mathcomp.boot.seq.all_iffP in exact t). Proof. meson [@mathcomp.boot.seq.all_iffLR]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.all_iffP lemmas". Abort.
Print Assumptions mathcomp_boot_seq_all_iffP_lemmas.
Lemma mathcomp_boot_seq_eqseqE_alone : ltac:(let t := type of @mathcomp.boot.seq.eqseqE in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.eqseqE alone". Abort.
Print Assumptions mathcomp_boot_seq_eqseqE_alone.
Lemma mathcomp_boot_seq_eqseq_cons_alone : ltac:(let t := type of @mathcomp.boot.seq.eqseq_cons in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.eqseq_cons alone". Abort.
Print Assumptions mathcomp_boot_seq_eqseq_cons_alone.
Lemma mathcomp_boot_seq_in_cons_alone : ltac:(let t := type of @mathcomp.boot.seq.in_cons in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.in_cons alone". Abort.
Print Assumptions mathcomp_boot_seq_in_cons_alone.
Lemma mathcomp_boot_seq_in_nil_alone : ltac:(let t := type of @mathcomp.boot.seq.in_nil in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.in_nil alone". Abort.
Print Assumptions mathcomp_boot_seq_in_nil_alone.
Lemma mathcomp_boot_seq_mem_seq1_lemmas : ltac:(let t := type of @mathcomp.boot.seq.mem_seq1 in exact t). Proof. meson [@mathcomp.boot.seq.in_cons; @Corelib.ssr.ssrbool.orbF]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.mem_seq1 lemmas". Abort.
Print Assumptions mathcomp_boot_seq_mem_seq1_lemmas.
Lemma mathcomp_boot_seq_mem_seq2_lemmas : ltac:(let t := type of @mathcomp.boot.seq.mem_seq2 in exact t). Proof. meson [@mathcomp.boot.seq.in_cons; @mathcomp.boot.seq.mem_seq1]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.mem_seq2 lemmas". Abort.
Print Assumptions mathcomp_boot_seq_mem_seq2_lemmas.
Lemma mathcomp_boot_seq_mem_seq3_lemmas : ltac:(let t := type of @mathcomp.boot.seq.mem_seq3 in exact t). Proof. meson [@mathcomp.boot.seq.in_cons; @mathcomp.boot.seq.mem_seq1]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.mem_seq3 lemmas". Abort.
Print Assumptions mathcomp_boot_seq_mem_seq3_lemmas.
Lemma mathcomp_boot_seq_mem_seq4_lemmas : ltac:(let t := type of @mathcomp.boot.seq.mem_seq4 in exact t). Proof. meson [@mathcomp.boot.seq.in_cons; @mathcomp.boot.seq.mem_seq1]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.mem_seq4 lemmas". Abort.
Print Assumptions mathcomp_boot_seq_mem_seq4_lemmas.
Lemma mathcomp_boot_seq_mem_rev_lemmas : ltac:(let t := type of @mathcomp.boot.seq.mem_rev in exact t). Proof. meson [@mathcomp.boot.seq.has_pred1; @mathcomp.boot.seq.has_rev]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.mem_rev lemmas". Abort.
Print Assumptions mathcomp_boot_seq_mem_rev_lemmas.
Lemma mathcomp_boot_seq_constant_nseq_lemmas : ltac:(let t := type of @mathcomp.boot.seq.constant_nseq in exact t). Proof. meson [@mathcomp.boot.seq.all_pred1_constant; @mathcomp.boot.seq.all_pred1_nseq]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.constant_nseq lemmas". Abort.
Print Assumptions mathcomp_boot_seq_constant_nseq_lemmas.
Lemma mathcomp_boot_seq_cons_uniq_alone : ltac:(let t := type of @mathcomp.boot.seq.cons_uniq in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.cons_uniq alone". Abort.
Print Assumptions mathcomp_boot_seq_cons_uniq_alone.
Lemma mathcomp_boot_seq_rcons_uniq_lemmas : ltac:(let t := type of @mathcomp.boot.seq.rcons_uniq in exact t). Proof. meson [@mathcomp.boot.seq.cats1; @mathcomp.boot.seq.uniq_catC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.rcons_uniq lemmas". Abort.
Print Assumptions mathcomp_boot_seq_rcons_uniq_lemmas.
Lemma mathcomp_boot_seq_leq_uniq_count_lemmas : ltac:(let t := type of @mathcomp.boot.seq.leq_uniq_count in exact t). Proof. meson [@mathcomp.boot.seq.leq_uniq_countP]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.leq_uniq_count lemmas". Abort.
Print Assumptions mathcomp_boot_seq_leq_uniq_count_lemmas.
Lemma mathcomp_boot_seq_has_undup_lemmas : ltac:(let t := type of @mathcomp.boot.seq.has_undup in exact t). Proof. meson [@mathcomp.boot.seq.eq_has_r; @mathcomp.boot.seq.mem_undup]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.has_undup lemmas". Abort.
Print Assumptions mathcomp_boot_seq_has_undup_lemmas.
Lemma mathcomp_boot_seq_all_undup_lemmas : ltac:(let t := type of @mathcomp.boot.seq.all_undup in exact t). Proof. meson [@mathcomp.boot.seq.eq_all_r; @mathcomp.boot.seq.mem_undup]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.all_undup lemmas". Abort.
Print Assumptions mathcomp_boot_seq_all_undup_lemmas.
Lemma mathcomp_boot_seq_index_size_lemmas : ltac:(let t := type of @mathcomp.boot.seq.index_size in exact t). Proof. meson [@mathcomp.boot.seq.find_size; @Corelib.ssr.ssrbool.is_true_true]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.index_size lemmas". Abort.
Print Assumptions mathcomp_boot_seq_index_size_lemmas.
Lemma mathcomp_boot_seq_index_mem_lemmas : ltac:(let t := type of @mathcomp.boot.seq.index_mem in exact t). Proof. meson [@mathcomp.boot.seq.has_find; @mathcomp.boot.seq.has_pred1]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.index_mem lemmas". Abort.
Print Assumptions mathcomp_boot_seq_index_mem_lemmas.
Lemma mathcomp_boot_seq_memNindex_lemmas : ltac:(let t := type of @mathcomp.boot.seq.memNindex in exact t). Proof. meson [@mathcomp.boot.seq.hasNfind; @mathcomp.boot.seq.has_pred1]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.memNindex lemmas". Abort.
Print Assumptions mathcomp_boot_seq_memNindex_lemmas.
Lemma mathcomp_boot_seq_in_take_leq_lemmas : ltac:(let t := type of @mathcomp.boot.seq.in_take_leq in exact t). Proof. meson [@mathcomp.boot.seq.has_pred1; @mathcomp.boot.seq.has_take_leq]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.in_take_leq lemmas". Abort.
Print Assumptions mathcomp_boot_seq_in_take_leq_lemmas.
Lemma mathcomp_boot_seq_index_uniq_lemmas : ltac:(let t := type of @mathcomp.boot.seq.index_uniq in exact t). Proof. meson [@mathcomp.boot.seq.nthK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.index_uniq lemmas". Abort.
Print Assumptions mathcomp_boot_seq_index_uniq_lemmas.
Lemma mathcomp_boot_seq_eqseq_rot_lemmas : ltac:(let t := type of @mathcomp.boot.seq.eqseq_rot in exact t). Proof. meson [@mathcomp.boot.eqtype.inj_eq; @mathcomp.boot.seq.rot_inj]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.eqseq_rot lemmas". Abort.
Print Assumptions mathcomp_boot_seq_eqseq_rot_lemmas.
Lemma mathcomp_boot_seq_perm_refl_lemmas : ltac:(let t := type of @mathcomp.boot.seq.perm_refl in exact t). Proof. meson [@Corelib.ssr.ssrfun.frefl; @mathcomp.boot.seq.permP]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.perm_refl lemmas". Abort.
Print Assumptions mathcomp_boot_seq_perm_refl_lemmas.
Lemma mathcomp_boot_seq_perm_trans_lemmas : ltac:(let t := type of @mathcomp.boot.seq.perm_trans in exact t). Proof. meson [@Corelib.ssr.ssrfun.ftrans; @mathcomp.boot.seq.permP]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.perm_trans lemmas". Abort.
Print Assumptions mathcomp_boot_seq_perm_trans_lemmas.
Lemma mathcomp_boot_seq_permEl_lemmas : ltac:(let t := type of @mathcomp.boot.seq.permEl in exact t). Proof. meson [@mathcomp.boot.seq.perm_refl]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.permEl lemmas". Abort.
Print Assumptions mathcomp_boot_seq_permEl_lemmas.
Lemma mathcomp_boot_seq_perm_rcons_lemmas : ltac:(let t := type of @mathcomp.boot.seq.perm_rcons in exact t). Proof. meson [@mathcomp.boot.seq.cats1; @mathcomp.boot.seq.perm_catC]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.perm_rcons lemmas". Abort.
Print Assumptions mathcomp_boot_seq_perm_rcons_lemmas.
Lemma mathcomp_boot_seq_perm_rotr_lemmas : ltac:(let t := type of @mathcomp.boot.seq.perm_rotr in exact t). Proof. meson [@mathcomp.boot.seq.perm_rot]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.perm_rotr lemmas". Abort.
Print Assumptions mathcomp_boot_seq_perm_rotr_lemmas.
Lemma mathcomp_boot_seq_perm_has_lemmas : ltac:(let t := type of @mathcomp.boot.seq.perm_has in exact t). Proof. meson [@mathcomp.boot.seq.eq_has_r; @mathcomp.boot.seq.perm_mem]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.perm_has lemmas". Abort.
Print Assumptions mathcomp_boot_seq_perm_has_lemmas.
Lemma mathcomp_boot_seq_perm_all_lemmas : ltac:(let t := type of @mathcomp.boot.seq.perm_all in exact t). Proof. meson [@mathcomp.boot.seq.eq_all_r; @mathcomp.boot.seq.perm_mem]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.perm_all lemmas". Abort.
Print Assumptions mathcomp_boot_seq_perm_all_lemmas.
Lemma mathcomp_boot_seq_perm_uniq_lemmas : ltac:(let t := type of @mathcomp.boot.seq.perm_uniq in exact t). Proof. meson [@mathcomp.boot.seq.eq_uniq; @mathcomp.boot.seq.perm_mem; @mathcomp.boot.seq.perm_size]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.perm_uniq lemmas". Abort.
Print Assumptions mathcomp_boot_seq_perm_uniq_lemmas.
Lemma mathcomp_boot_seq_size_rotr_lemmas : ltac:(let t := type of @mathcomp.boot.seq.size_rotr in exact t). Proof. meson [@mathcomp.boot.seq.size_rot]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.size_rotr lemmas". Abort.
Print Assumptions mathcomp_boot_seq_size_rotr_lemmas.
Lemma mathcomp_boot_seq_mem_rotr_lemmas : ltac:(let t := type of @mathcomp.boot.seq.mem_rotr in exact t). Proof. meson [@mathcomp.boot.seq.mem_rot]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.mem_rotr lemmas". Abort.
Print Assumptions mathcomp_boot_seq_mem_rotr_lemmas.
Lemma mathcomp_boot_seq_rotr1_rcons_lemmas : ltac:(let t := type of @mathcomp.boot.seq.rotr1_rcons in exact t). Proof. meson [@mathcomp.boot.seq.rot1_cons; @mathcomp.boot.seq.rotK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.rotr1_rcons lemmas". Abort.
Print Assumptions mathcomp_boot_seq_rotr1_rcons_lemmas.
Lemma mathcomp_boot_seq_has_rotr_lemmas : ltac:(let t := type of @mathcomp.boot.seq.has_rotr in exact t). Proof. meson [@mathcomp.boot.seq.has_rot]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.has_rotr lemmas". Abort.
Print Assumptions mathcomp_boot_seq_has_rotr_lemmas.
Lemma mathcomp_boot_seq_rotr_uniq_lemmas : ltac:(let t := type of @mathcomp.boot.seq.rotr_uniq in exact t). Proof. meson [@mathcomp.boot.seq.rot_uniq]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.rotr_uniq lemmas". Abort.
Print Assumptions mathcomp_boot_seq_rotr_uniq_lemmas.
Lemma mathcomp_boot_seq_rotr_inj_lemmas : ltac:(let t := type of @mathcomp.boot.seq.rotr_inj in exact t). Proof. meson [@Corelib.ssr.ssrfun.can_inj; @mathcomp.boot.seq.rotrK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.rotr_inj lemmas". Abort.
Print Assumptions mathcomp_boot_seq_rotr_inj_lemmas.
Lemma mathcomp_boot_seq_rotS_lemmas : ltac:(let t := type of @mathcomp.boot.seq.rotS in exact t). Proof. meson [@mathcomp.boot.seq.rotD]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.rotS lemmas". Abort.
Print Assumptions mathcomp_boot_seq_rotS_lemmas.
Lemma mathcomp_boot_seq_mask0s_alone : ltac:(let t := type of @mathcomp.boot.seq.mask0s in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.mask0s alone". Abort.
Print Assumptions mathcomp_boot_seq_mask0s_alone.
Lemma mathcomp_boot_seq_subseq0_alone : ltac:(let t := type of @mathcomp.boot.seq.subseq0 in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.subseq0 alone". Abort.
Print Assumptions mathcomp_boot_seq_subseq0_alone.
Lemma mathcomp_boot_seq_prefix_subseq_lemmas : ltac:(let t := type of @mathcomp.boot.seq.prefix_subseq in exact t). Proof. meson [@mathcomp.boot.seq.cat_subseq; @mathcomp.boot.seq.cats0; @Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.seq.sub0seq; @mathcomp.boot.seq.subseq_refl]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.prefix_subseq lemmas". Abort.
Print Assumptions mathcomp_boot_seq_prefix_subseq_lemmas.
Lemma mathcomp_boot_seq_take_subseq_lemmas : ltac:(let t := type of @mathcomp.boot.seq.take_subseq in exact t). Proof. meson [@mathcomp.boot.seq.cat_take_drop; @Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.seq.prefix_subseq]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.take_subseq lemmas". Abort.
Print Assumptions mathcomp_boot_seq_take_subseq_lemmas.
Lemma mathcomp_boot_seq_drop_subseq_lemmas : ltac:(let t := type of @mathcomp.boot.seq.drop_subseq in exact t). Proof. meson [@mathcomp.boot.seq.cat_take_drop; @Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.seq.suffix_subseq]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.drop_subseq lemmas". Abort.
Print Assumptions mathcomp_boot_seq_drop_subseq_lemmas.
Lemma mathcomp_boot_seq_cons_subseq_lemmas : ltac:(let t := type of @mathcomp.boot.seq.cons_subseq in exact t). Proof. meson [@mathcomp.boot.seq.subseq_cons; @mathcomp.boot.seq.subseq_trans]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.cons_subseq lemmas". Abort.
Print Assumptions mathcomp_boot_seq_cons_subseq_lemmas.
Lemma mathcomp_boot_seq_subseq_rcons_lemmas : ltac:(let t := type of @mathcomp.boot.seq.subseq_rcons in exact t). Proof. meson [@mathcomp.boot.seq.cats1; @Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.seq.prefix_subseq]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.subseq_rcons lemmas". Abort.
Print Assumptions mathcomp_boot_seq_subseq_rcons_lemmas.
Lemma mathcomp_boot_seq_take_uniq_lemmas : ltac:(let t := type of @mathcomp.boot.seq.take_uniq in exact t). Proof. meson [@mathcomp.boot.seq.subseq_uniq; @mathcomp.boot.seq.take_subseq]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.take_uniq lemmas". Abort.
Print Assumptions mathcomp_boot_seq_take_uniq_lemmas.
Lemma mathcomp_boot_seq_drop_uniq_lemmas : ltac:(let t := type of @mathcomp.boot.seq.drop_uniq in exact t). Proof. meson [@mathcomp.boot.seq.drop_subseq; @mathcomp.boot.seq.subseq_uniq]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.drop_uniq lemmas". Abort.
Print Assumptions mathcomp_boot_seq_drop_uniq_lemmas.
Lemma mathcomp_boot_seq_rem_cons_alone : ltac:(let t := type of @mathcomp.boot.seq.rem_cons in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.rem_cons alone". Abort.
Print Assumptions mathcomp_boot_seq_rem_cons_alone.
Lemma mathcomp_boot_seq_rem_uniq_lemmas : ltac:(let t := type of @mathcomp.boot.seq.rem_uniq in exact t). Proof. meson [@mathcomp.boot.seq.rem_subseq; @mathcomp.boot.seq.subseq_uniq]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.rem_uniq lemmas". Abort.
Print Assumptions mathcomp_boot_seq_rem_uniq_lemmas.
Lemma mathcomp_boot_seq_mem_rem_lemmas : ltac:(let t := type of @mathcomp.boot.seq.mem_rem in exact t). Proof. meson [@mathcomp.boot.seq.mem_subseq; @mathcomp.boot.seq.rem_subseq]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.mem_rem lemmas". Abort.
Print Assumptions mathcomp_boot_seq_mem_rem_lemmas.
Lemma mathcomp_boot_seq_map_cons_alone : ltac:(let t := type of @mathcomp.boot.seq.map_cons in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.map_cons alone". Abort.
Print Assumptions mathcomp_boot_seq_map_cons_alone.
Lemma mathcomp_boot_seq_inj_onth_map_lemmas : ltac:(let t := type of @mathcomp.boot.seq.inj_onth_map in exact t). Proof. meson [@mathcomp.boot.ssrfun.inj_omap; @mathcomp.boot.seq.onth_map]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.inj_onth_map lemmas". Abort.
Print Assumptions mathcomp_boot_seq_inj_onth_map_lemmas.
Lemma mathcomp_boot_seq_map_inj_uniq_lemmas : ltac:(let t := type of @mathcomp.boot.seq.map_inj_uniq in exact t). Proof. meson [@Corelib.ssr.ssrbool.in2W; @mathcomp.boot.seq.map_inj_in_uniq]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.map_inj_uniq lemmas". Abort.
Print Assumptions mathcomp_boot_seq_map_inj_uniq_lemmas.
Lemma mathcomp_boot_seq_mem_pmap_sub_lemmas : ltac:(let t := type of @mathcomp.boot.seq.mem_pmap_sub in exact t). Proof. meson [@mathcomp.boot.seq.can2_mem_pmap; @mathcomp.boot.eqtype.insubK; @mathcomp.boot.eqtype.valK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.mem_pmap_sub lemmas". Abort.
Print Assumptions mathcomp_boot_seq_mem_pmap_sub_lemmas.
Lemma mathcomp_boot_seq_eq_mkseq_lemmas : ltac:(let t := type of @mathcomp.boot.seq.eq_mkseq in exact t). Proof. meson [@mathcomp.boot.seq.eq_map]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.eq_mkseq lemmas". Abort.
Print Assumptions mathcomp_boot_seq_eq_mkseq_lemmas.
Lemma mathcomp_boot_seq_foldr_rcons_lemmas : ltac:(let t := type of @mathcomp.boot.seq.foldr_rcons in exact t). Proof. meson [@mathcomp.boot.seq.cats1; @mathcomp.boot.seq.foldr_cat]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.foldr_rcons lemmas". Abort.
Print Assumptions mathcomp_boot_seq_foldr_rcons_lemmas.
Lemma mathcomp_boot_seq_foldl_rcons_lemmas : ltac:(let t := type of @mathcomp.boot.seq.foldl_rcons in exact t). Proof. meson [@mathcomp.boot.seq.cats1; @mathcomp.boot.seq.foldl_cat]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.foldl_rcons lemmas". Abort.
Print Assumptions mathcomp_boot_seq_foldl_rcons_lemmas.
Lemma mathcomp_boot_seq_shape_rev_lemmas : ltac:(let t := type of @mathcomp.boot.seq.shape_rev in exact t). Proof. meson [@mathcomp.boot.seq.map_rev]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.shape_rev lemmas". Abort.
Print Assumptions mathcomp_boot_seq_shape_rev_lemmas.
Lemma mathcomp_boot_seq_prefixs0_alone : ltac:(let t := type of @mathcomp.boot.seq.prefixs0 in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.prefixs0 alone". Abort.
Print Assumptions mathcomp_boot_seq_prefixs0_alone.
Lemma mathcomp_boot_seq_prefix_cons_alone : ltac:(let t := type of @mathcomp.boot.seq.prefix_cons in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.prefix_cons alone". Abort.
Print Assumptions mathcomp_boot_seq_prefix_cons_alone.
Lemma mathcomp_boot_seq_prefix_rcons_lemmas : ltac:(let t := type of @mathcomp.boot.seq.prefix_rcons in exact t). Proof. meson [@mathcomp.boot.seq.cats1; @Corelib.ssr.ssrbool.is_true_true; @mathcomp.boot.seq.prefix_prefix]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.prefix_rcons lemmas". Abort.
Print Assumptions mathcomp_boot_seq_prefix_rcons_lemmas.
Lemma mathcomp_boot_seq_suffix_refl_lemmas : ltac:(let t := type of @mathcomp.boot.seq.suffix_refl in exact t). Proof. meson [@mathcomp.boot.seq.prefix_refl]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.suffix_refl lemmas". Abort.
Print Assumptions mathcomp_boot_seq_suffix_refl_lemmas.
Lemma mathcomp_boot_seq_suffixs0_lemmas : ltac:(let t := type of @mathcomp.boot.seq.suffixs0 in exact t). Proof. meson [@mathcomp.boot.seq.nilpE; @mathcomp.boot.seq.prefixs0; @mathcomp.boot.seq.rev_nilp]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.suffixs0 lemmas". Abort.
Print Assumptions mathcomp_boot_seq_suffixs0_lemmas.
Lemma mathcomp_boot_seq_suffix0s_lemmas : ltac:(let t := type of @mathcomp.boot.seq.suffix0s in exact t). Proof. meson [@mathcomp.boot.seq.prefix0s]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.suffix0s lemmas". Abort.
Print Assumptions mathcomp_boot_seq_suffix0s_lemmas.
Lemma mathcomp_boot_seq_prefix_rev_alone : ltac:(let t := type of @mathcomp.boot.seq.prefix_rev in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.prefix_rev alone". Abort.
Print Assumptions mathcomp_boot_seq_prefix_rev_alone.
Lemma mathcomp_boot_seq_prefix_revLR_lemmas : ltac:(let t := type of @mathcomp.boot.seq.prefix_revLR in exact t). Proof. meson [@mathcomp.boot.seq.prefix_rev; @mathcomp.boot.seq.revK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.prefix_revLR lemmas". Abort.
Print Assumptions mathcomp_boot_seq_prefix_revLR_lemmas.
Lemma mathcomp_boot_seq_suffix_revLR_lemmas : ltac:(let t := type of @mathcomp.boot.seq.suffix_revLR in exact t). Proof. meson [@mathcomp.boot.seq.prefix_rev; @mathcomp.boot.seq.revK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.seq.suffix_revLR lemmas". Abort.
Print Assumptions mathcomp_boot_seq_suffix_revLR_lemmas.
