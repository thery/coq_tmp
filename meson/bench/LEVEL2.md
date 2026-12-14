# Level 2 candidates (mathcomp boot)

Lemmas whose proof only combines other lemmas, found by
`bench/level2.ml` (criterion in its header): a future first-order bench
(prove the lemma from the lemmas its proof cites).

| file | lemmas with a proof | candidates |
|---|---|---|
| ssrbool.v | 7 | 0 |
| ssrfun.v | 8 | 0 |
| eqtype.v | 113 | 35 |
| ssrnat.v | 484 | 46 |
| seq.v | 813 | 69 |
| choice.v | 29 | 0 |
| path.v | 216 | 31 |
| div.v | 213 | 1 |
| fintype.v | 319 | 69 |
| fingraph.v | 136 | 37 |
| tuple.v | 99 | 8 |
| finfun.v | 44 | 5 |
| bigop.v | 286 | 51 |
| monoid.v | 151 | 21 |
| nmodule.v | 118 | 10 |
| finset.v | 422 | 20 |
| prime.v | 193 | 12 |
| binomial.v | 56 | 1 |
| generic_quotient.v | 40 | 1 |
| ssrAC.v | 8 | 0 |

| file | lemma | cited lemmas |
|---|---|---|
| eqtype.v | eq_refl | eqP |
| eqtype.v | eq_sym | eqP |
| eqtype.v | contraTeq | eqP contraTT |
| eqtype.v | contraNeq | eqP contraNT |
| eqtype.v | contraFeq | negbT contraNeq |
| eqtype.v | contraPeq | contraTeq isT |
| eqtype.v | contra_not_eq | contraPeq HP |
| eqtype.v | contra_not_neq | contra_notN eqP |
| eqtype.v | contraTneq | contraTN eqP |
| eqtype.v | contraNneq | contraNN eqP |
| eqtype.v | contraFneq | negbT contraNneq |
| eqtype.v | contraPneq | contraPN eqP |
| eqtype.v | contra_eqN | eqP contraL |
| eqtype.v | contra_eqF | eqP contraTF |
| eqtype.v | contra_eqT | eqP contraLR |
| eqtype.v | contra_eq_not | eqP contraTnot |
| eqtype.v | contra_eq | eqP contraTeq |
| eqtype.v | contra_eq_neq | contra_eqN eqP |
| eqtype.v | ifN_eq | ifN |
| eqtype.v | eq_axiomK | eq_irrelevance |
| eqtype.v | bool_irrelevance | eq_irrelevance |
| eqtype.v | pred1E | eq_sym |
| eqtype.v | predD1P | iffP andP eqP |
| eqtype.v | can_eq | can_inj inj_eq |
| eqtype.v | bij_eq | bij_inj inj_eq |
| eqtype.v | can_in_eq | can_in_inj inj_in_eq |
| eqtype.v | inv_eq | can2_eq |
| eqtype.v | invariant_inj | inj_eq |
| eqtype.v | compareP | sumboolP |
| eqtype.v | SubK | SubK_subproof |
| eqtype.v | insubN | negPf insubF |
| eqtype.v | val_inj | pcan_inj valK |
| eqtype.v | innew_val | val_inj SubK |
| eqtype.v | val_eqP | inj_eqAxiom val_inj |
| eqtype.v | val_eqE | val_eqP eqP |
| ssrnat.v | nat_irrelevance | eq_irrelevance |
| ssrnat.v | subSnn | addnK |
| ssrnat.v | prednK | ltn_predK |
| ssrnat.v | leq_ltn_trans | leq_trans |
| ssrnat.v | ltnW | leq_trans |
| ssrnat.v | leqW | ltnW |
| ssrnat.v | ltn_trans | ltnW leq_trans |
| ssrnat.v | ltn_ltP | leq_leP |
| ssrnat.v | ltP | leP |
| ssrnat.v | leq_addl | leq_add2r |
| ssrnat.v | subnSK | subSn |
| ssrnat.v | leq_sub | leq_sub2r leq_sub2l leq_trans |
| ssrnat.v | maxnn | maxn_idPl |
| ssrnat.v | minnn | minn_idPl |
| ssrnat.v | ltn_min | leq_min |
| ssrnat.v | maxnK | minn_idPr leq_maxl |
| ssrnat.v | maxKn | minn_idPl leq_maxr |
| ssrnat.v | minnK | maxn_idPr geq_minl |
| ssrnat.v | minKn | maxn_idPl geq_minr |
| ssrnat.v | iter_succn_0 | iter_succn |
| ssrnat.v | mul1n | addn0 |
| ssrnat.v | mulSnr | addnC |
| ssrnat.v | sqrn_gt0 | ltn_sqr |
| ssrnat.v | sqrn_inj | expIn |
| ssrnat.v | ltnW_homo | homoW |
| ssrnat.v | inj_homo_ltn | inj_homo |
| ssrnat.v | ltnW_nhomo | homoW |
| ssrnat.v | inj_nhomo_ltn | inj_homo |
| ssrnat.v | incn_inj | mono_inj |
| ssrnat.v | decn_inj | mono_inj |
| ssrnat.v | leqW_mono | anti_mono |
| ssrnat.v | leqW_nmono | anti_mono |
| ssrnat.v | leq_mono | total_homo_mono |
| ssrnat.v | leq_nmono | total_homo_mono |
| ssrnat.v | ltnW_homo_in | homoW_in |
| ssrnat.v | ltnW_nhomo_in | homoW_in |
| ssrnat.v | inj_homo_ltn_in | inj_homo_in |
| ssrnat.v | inj_nhomo_ltn_in | inj_homo_in |
| ssrnat.v | incn_inj_in | mono_inj_in |
| ssrnat.v | decn_inj_in | mono_inj_in |
| ssrnat.v | leqW_mono_in | anti_mono_in |
| ssrnat.v | leqW_nmono_in | anti_mono_in |
| ssrnat.v | leq_mono_in | total_homo_mono_in |
| ssrnat.v | leq_nmono_in | total_homo_mono_in |
| ssrnat.v | leq_pfact | leq_mono_in ltn_fact |
| ssrnat.v | ltn_pfact | leqW_mono_in leq_pfact |
| seq.v | filter_id | all_filterP filter_all |
| seq.v | has_seq1 | orbF |
| seq.v | all_seq1 | andbT |
| seq.v | take_size | take_oversize |
| seq.v | size_take_min | size_take |
| seq.v | rot_size | rot_oversize |
| seq.v | rot_inj | can_inj rotK |
| seq.v | rcons_injl | rcons_inj |
| seq.v | rcons_injr | rcons_inj |
| seq.v | size_eq0 | sameP nilP eqP |
| seq.v | mem_head | predU1l |
| seq.v | allss | allP |
| seq.v | allPP | iffP allP aP |
| seq.v | constant_nseq | all_pred1_constant all_pred1_nseq |
| seq.v | leq_uniq_count | leq_uniq_countP |
| seq.v | index_uniq | nthK |
| seq.v | eqseq_rot | inj_eq rot_inj |
| seq.v | rot_to | rot_index RotToSpec |
| seq.v | perm_refl | permP |
| seq.v | perm_sym | permP |
| seq.v | perm_rotr | perm_rot |
| seq.v | perm_has | perm_mem eq_has_r |
| seq.v | perm_all | perm_mem eq_all_r |
| seq.v | rotr_inj | can_inj rotrK |
| seq.v | suffix_subseq | cat_subseq sub0seq |
| seq.v | cons_subseq | subseq_trans subseq_cons |
| seq.v | take_uniq | subseq_uniq take_subseq |
| seq.v | drop_uniq | subseq_uniq drop_subseq |
| seq.v | rem_uniq | subseq_uniq rem_subseq |
| seq.v | mem_rem | mem_subseq rem_subseq |
| seq.v | eq_from_onth | eq_onthP |
| seq.v | eq_from_onth_le | eq_onthP |
| seq.v | map_inj_uniq | map_inj_in_uniq in2W |
| seq.v | mem_pmap_sub | can2_mem_pmap insubK valK |
| seq.v | pmap_sub_uniq | pmap_uniq insubK |
| seq.v | eq_mkseq | eq_map |
| seq.v | shape_rev | map_rev |
| seq.v | suffix_refl | prefix_refl |
| seq.v | suffix0s | prefix0s |
| seq.v | prefix_infix | prefixW |
| seq.v | catl_infix | infix_trans suffixW suffix_suffix |
| seq.v | infix_catl | infix_trans suffix_infix |
| seq.v | prefix_infix_trans | prefixW infix_trans |
| seq.v | suffix_infix_trans | suffixW infix_trans |
| seq.v | mem_infix | infixW subH mem_subseq |
| seq.v | infix_uniq | infixW subseq_uniq subH |
| seq.v | prefix_uniq | prefixW infix_uniq preH |
| seq.v | suffix_uniq | suffixW infix_uniq preH |
| seq.v | size_infix | infixW size_subseq |
| seq.v | size_prefix | prefixW size_infix |
| seq.v | size_suffix | suffixW size_infix |
| seq.v | allpairs1l | cats0 |
| seq.v | allpairs1r | flatten_map1 |
| seq.v | mem_allpairs_catr | perm_mem permPl perm_allpairs_catr |
| seq.v | mem_allpairs_consr | perm_mem permPl perm_allpairs_consr |
| seq.v | mem_allpairs_rconsr | perm_mem permPl allpairs_rconsr |
| seq.v | allpairs_f | allpairs_f_dep |
| seq.v | perm_allpairs | perm_allpairs_dep |
| seq.v | mem_allpairs | mem_allpairs_dep |
| seq.v | allrel_consr | all_predI |
| seq.v | allrel1l | andbT |
| seq.v | allrel_catl | all_cat |
| seq.v | sub_allrel | sub_in_allrel all_predT in2W |
| seq.v | eq_allrel | eq_in_allrel all_predT |
| seq.v | allrel_mapl | all_map |
| seq.v | allrel_revl | all_rev |
| seq.v | eq_allrel_meml | eq_all_r |
| seq.v | sub_pairwise | sub_in_pairwise all_predT in2W |
| seq.v | eq_pairwise | eq_in_pairwise all_predT |
| path.v | eq_in_path | idP sub_in_path |
| path.v | eq_in_cycle | idP sub_in_cycle |
| path.v | eq_in_sorted | idP sub_in_sorted |
| path.v | path_mask_in | sorted_mask_in true |
| path.v | order_path_min | order_path_min_in all_predT in3W |
| path.v | path_sortedE | path_sorted_inE all_predT |
| path.v | sorted_pairwise | sorted_pairwise_in all_predT |
| path.v | path_pairwise | path_pairwise_in all_predT |
| path.v | sorted_mask | sorted_mask_in all_predT |
| path.v | sorted_filter | sorted_filter_in all_predT |
| path.v | path_mask | path_mask_in all_predT |
| path.v | path_filter | path_filter_in all_predT |
| path.v | sorted_ltn_nth | sorted_ltn_nth_in all_predT |
| path.v | sorted_leq_nth | sorted_leq_nth_in all_predT |
| path.v | subseq_path | subseq_path_in in3W |
| path.v | subseq_sorted | subseq_sorted_in in3W |
| path.v | undup_path | subseq_path undup_subseq |
| path.v | undup_sorted | subseq_sorted undup_subseq |
| path.v | mem2lf | contraNF mem2l |
| path.v | mem2rf | contraNF mem2r |
| path.v | size_merge | count_merge predT |
| path.v | merge_map | esym map_merge |
| path.v | sort_map | esym map_sort |
| path.v | mem_sort | perm_mem permPl perm_sort |
| path.v | sort_uniq | perm_uniq permPl perm_sort |
| path.v | size_sort | count_sort predT |
| path.v | eq_fpath | eq_frel eq_path |
| path.v | eq_fcycle | eq_frel eq_cycle |
| path.v | nextE | esym eqP next_cycle f_p |
| path.v | next_rotr | next_rot |
| path.v | prev_rotr | prev_rot |
| div.v | lcm0n | div0n |
| fintype.v | enumT | filter_predT |
| fintype.v | enum0 | filter_pred0 |
| fintype.v | eq_enum | eq_filter |
| fintype.v | eq_card0 | eq_card_trans card0 |
| fintype.v | eq_cardT | eq_card_trans cardT |
| fintype.v | eq_card1 | eq_card_trans card1 |
| fintype.v | fintype0 | card0_eq |
| fintype.v | subset_predT | subsetP |
| fintype.v | predT_subset | subsetP |
| fintype.v | subset_trans | subsetP |
| fintype.v | subset_all | sameP subsetP allP |
| fintype.v | disjointW | disjointWl disjointWr |
| fintype.v | disjoint0 | pred0P |
| fintype.v | disjoint_cons | disjointU1 |
| fintype.v | forallP | 'forall_idP |
| fintype.v | eqfunP | 'forall_eqP |
| fintype.v | forall_inP | 'forall_implyP |
| fintype.v | forall_inPP | iffP forall_inP |
| fintype.v | eqfun_inP | forall_inPP fun |
| fintype.v | existsP | 'exists_idP |
| fintype.v | exists_eqP | 'exists_eqP |
| fintype.v | exists_eq_inP | exists_inPP fun |
| fintype.v | eq_existsb_in | eq_existsb andb_id2l |
| fintype.v | negb_exists | negbLR esym eq_existsb negbK |
| fintype.v | size_codom | size_image |
| fintype.v | f_iinv | s2valP' iinv_proof |
| fintype.v | mem_iinv | s2valP iinv_proof |
| fintype.v | codom_f | image_f |
| fintype.v | card_image | card_in_image in2W |
| fintype.v | card_codom | card_image |
| fintype.v | leq_card | leq_card_in in2W |
| fintype.v | injF_onto | inj_card_onto |
| fintype.v | invF_f | iinv_f |
| fintype.v | f_invF | f_iinv |
| fintype.v | injF_bij | inj_card_bij |
| fintype.v | canF_sym | bij_can_sym injF_bij can_inj fK |
| fintype.v | canF_LR | canLR canF_sym |
| fintype.v | canF_RL | canRL canF_sym |
| fintype.v | canF_eq | can2_eq fK canF_sym |
| fintype.v | eq_codom | eq_image |
| fintype.v | eq_card_sub | eq_card_trans card_sub |
| fintype.v | card_sig | card_sub |
| fintype.v | seq_sub_axiom | Finite.uniq_enumP undup_uniq mem_seq_sub_enum |
| fintype.v | ltn_ord | valP |
| fintype.v | ord_inj | val_inj |
| fintype.v | nth_ord_enum | val_inj nth_enum_ord |
| fintype.v | widen_ord_proof | leq_trans |
| fintype.v | cast_ord_id | val_inj |
| fintype.v | cast_ord_comp | val_inj |
| fintype.v | cast_ordK | val_inj |
| fintype.v | cast_ordKV | val_inj |
| fintype.v | cast_ord_inj | can_inj cast_ordK |
| fintype.v | ordS_inj | bij_inj ordS_bij |
| fintype.v | ord_pred_inj | bij_inj ord_pred_bij |
| fintype.v | rev_ord_inj | inv_inj rev_ordK |
| fintype.v | nth_codom | nth_image |
| fintype.v | nth_enum_rank | nth_enum_rank_in |
| fintype.v | enum_rankK_in | nth_enum_rank_in |
| fintype.v | enum_rankK | enum_rankK_in |
| fintype.v | enum_valK | enum_valK_in |
| fintype.v | enum_rank_inj | can_inj enum_rankK |
| fintype.v | enum_val_inj | can_inj enum_valK_in enum_valP |
| fintype.v | bumpS | addnS |
| fintype.v | unbumpS | unbumpDl |
| fintype.v | neq_lift | neq_bump |
| fintype.v | eq_liftF | negbTE neq_lift |
| fintype.v | lshift_subproof | leq_trans valP leq_addr |
| fintype.v | leq_ord | valP |
| fintype.v | eq_card_prod | eq_card_trans card_prod |
| fingraph.v | same_connect | sym_left_transitive connect_trans |
| fingraph.v | same_connect_r | sym_right_transitive connect_trans |
| fingraph.v | same_connect1 | connect1 same_connect |
| fingraph.v | same_connect1r | connect1 same_connect_r |
| fingraph.v | root_root | esym rootP connect_root |
| fingraph.v | roots_root | eqP root_root |
| fingraph.v | root_connect | sameP eqP rootP |
| fingraph.v | connect_closed | connect1 same_connect_r |
| fingraph.v | subset_closure | subsetP mem_closure |
| fingraph.v | fconnect1 | fconnect_iter |
| fingraph.v | fconnect_finv | fconnect_iter |
| fingraph.v | size_orbit | size_traject |
| fingraph.v | f_finv | in1T f_finv_in in2W |
| fingraph.v | finv_f | in1T finv_f_in in2W |
| fingraph.v | finv_inj | can_inj f_finv |
| fingraph.v | fconnect_sym | in2T fconnect_sym_in in2W |
| fingraph.v | iter_order | in1T iter_order_in in2W |
| fingraph.v | cycle_orbit | in1T cycle_orbit_in in2W |
| fingraph.v | fcard_finv | eq_n_comp same_fconnect_finv |
| fingraph.v | fclosed1 | eqxx |
| fingraph.v | finv_cycle | finv_in |
| fingraph.v | f_finv_cycle | f_finv_in |
| fingraph.v | finv_f_cycle | finv_f_in |
| fingraph.v | finv_inj_cycle | finv_inj_in |
| fingraph.v | iter_finv_cycle | iter_finv_in |
| fingraph.v | cycle_orbit_cycle | cycle_orbit_in |
| fingraph.v | fpath_finv_cycle | fpath_finv_in |
| fingraph.v | fpath_finv_f_cycle | fpath_finv_f_in |
| fingraph.v | fpath_f_finv_cycle | fpath_f_finv_in |
| fingraph.v | order_id_cycle | orbitPcycle |
| fingraph.v | fconnect_f | idP orbitPcycle |
| fingraph.v | froot_id | eqP froots_id |
| fingraph.v | eq_fconnect | eq_connect eq_rf |
| fingraph.v | eq_fcard | eq_n_comp eq_fconnect |
| fingraph.v | eq_froot | eq_root eq_rf |
| fingraph.v | eq_froots | eq_roots eq_rf |
| fingraph.v | finv_inv | finv_eq_can f_finv injf |
| tuple.v | size_tuple | eqP valP |
| tuple.v | widen_bseq_id | val_inj |
| tuple.v | widen_bseqK | val_inj |
| tuple.v | widen_bseq_trans | val_inj |
| tuple.v | widen_bseq_in_bseq | val_inj |
| tuple.v | bseq_tagged_tupleK | val_inj |
| tuple.v | bseq_tagged_tuple_bij | Bijective tagged_tuple_bseqK bseq_tagged_tupleK |
| tuple.v | tagged_tuple_bseq_bij | Bijective bseq_tagged_tupleK tagged_tuple_bseqK |
| finfun.v | tfgraph_inj | pcan_inj tfgraphK |
| finfun.v | familyP | forallP |
| finfun.v | eq_ffun | eq_dffun |
| finfun.v | fgraph_codom | esym val_inj codom_ffun |
| finfun.v | ffun_onP | forallP |
| bigop.v | mulmA | opA |
| bigop.v | mulmC | opC |
| bigop.v | mul1m | op1m |
| bigop.v | mulm1 | opm1 |
| bigop.v | mul0m | mul_zerol |
| bigop.v | mulm0 | mul_zeror |
| bigop.v | addmA | mulmA |
| bigop.v | addmC | mulmC |
| bigop.v | addmCA | mulmCA |
| bigop.v | addmAC | mulmAC |
| bigop.v | add0m | mul1m |
| bigop.v | addm0 | mulm1 |
| bigop.v | mulmDl | mul_op_Dl |
| bigop.v | mulmDr | mul_op_Dr |
| bigop.v | big_ind3 | big_rec3 K_F Kop |
| bigop.v | big_ind2 | big_rec2 K_F Kop |
| bigop.v | big_ind | big_rec K_F Kop |
| bigop.v | big_endo | big_morph |
| bigop.v | big_andbC | eq_bigl andbC |
| bigop.v | big_map_id | big_map |
| bigop.v | big_condT | eq_bigl andbT |
| bigop.v | eq_big_nat | congr_big_nat |
| bigop.v | big_ltn | big_ltn_cond |
| bigop.v | big_ord_widen | big_ord_widen_cond predT |
| bigop.v | big_mask | big_mask_tuple in_tuple |
| bigop.v | big_ord_narrow | big_ord_narrow_cond predT |
| bigop.v | big_ord_narrow_leq | big_ord_narrow_cond_leq predT |
| bigop.v | big_nseq | big_nseq_cond |
| bigop.v | reindex_inj | reindex onW_bij injF_bij |
| bigop.v | big_allpairs_idem | big_allpairs_dep_idem |
| bigop.v | pair_big_idem | pair_big_dep_idem |
| bigop.v | pair_bigA_idem | pair_big_dep_idem |
| bigop.v | big_allpairs | big_allpairs_dep |
| bigop.v | big_split | big_split_idem mul1m |
| bigop.v | bigID | bigID_idem mul1m |
| bigop.v | bigU | bigU_idem mul1m |
| bigop.v | sig_big_dep | sig_big_dep_idem mul1m |
| bigop.v | pair_big_dep | pair_big_dep_idem mul1m |
| bigop.v | pair_big | pair_big_idem mul1m |
| bigop.v | pair_bigA | pair_bigA_idem mul1m |
| bigop.v | exchange_big_dep | exchange_big_dep_idem mul1m |
| bigop.v | exchange_big | exchange_big_idem mul1m |
| bigop.v | exchange_big_dep_nat | exchange_big_dep_nat_idem mul1m |
| bigop.v | exchange_big_nat | exchange_big_nat_idem mul1m |
| bigop.v | bigA_distr_big | bigA_distr_big_dep |
| bigop.v | sumnE | foldrE |
| bigop.v | prodn_gt0 | prodn_cond_gt0 |
| bigop.v | leq_bigmax_cond | leq_bigmax_seq |
| bigop.v | leq_bigmax | leq_bigmax_cond |
| bigop.v | bigmax_sup | leq_trans leq_bigmax_cond i0 |
| bigop.v | expn_sum | big_morph expnD |
| monoid.v | commuteX2 | commuteX commute_sym |
| monoid.v | invg_inj | can_inj invgK |
| monoid.v | eqg_inv | can_eq invgK |
| monoid.v | eqg_invLR | inv_eq invgK |
| monoid.v | mulgI | can_inj mulKg |
| monoid.v | mulIg | can_inj mulgK |
| monoid.v | divgI | mulgI invg_inj |
| monoid.v | divIg | mulIg |
| monoid.v | divg1_eq | mulg1_eq invg_inj |
| monoid.v | divg_eq | can2_eq divgK mulgK |
| monoid.v | conjg_inj | can_inj conjgK |
| monoid.v | commg1 | eqP commgP commute1 |
| monoid.v | commgg | eqP commgP |
| monoid.v | commgXg | eqP commgP commuteX |
| monoid.v | commgVg | eqP commgP commuteV |
| monoid.v | commgXVg | eqP commgP commuteV commuteX |
| monoid.v | gmulf_prod | big_morph f gmulfM gmulf1 |
| monoid.v | gpredXNn | gpredVr gpredXn |
| monoid.v | valM | gmulfM |
| monoid.v | val1 | gmulf1 |
| monoid.v | val1 | SubK |
| nmodule.v | commuteT | addrC |
| nmodule.v | raddf0 | nmod_morphism_subproof.1 |
| nmodule.v | raddfD | nmod_morphism_subproof.2 |
| nmodule.v | rpred0D | nmod_closed_subproof |
| nmodule.v | rpredNr | oppr_closed_subproof |
| nmodule.v | rpredN | gpredV to_pmultiplicative S |
| nmodule.v | valD | raddfD |
| nmodule.v | val0 | raddf0 |
| nmodule.v | valB | raddfB |
| nmodule.v | valN | raddfN |
| finset.v | eqsVneq | eqVneq |
| finset.v | eqEsubset | eqP subset_eqP setP |
| finset.v | in_setU | in_set |
| finset.v | setUSS | setSU subset_trans sAC setUS |
| finset.v | in_setI | in_set |
| finset.v | setISS | setSI subset_trans sAC setIS |
| finset.v | in_setC | in_set |
| finset.v | setC_inj | can_inj setCK |
| finset.v | in_setD | in_set |
| finset.v | setDSS | setSD subset_trans sAC setDS |
| finset.v | cardsE | eq_card in_set |
| finset.v | subsetU1 | subsetUr |
| finset.v | setXnS | subsetP setXnP xA |
| finset.v | can2_imset_pre | can2_in_imset_pre in1W |
| finset.v | bigcup_max | subset_trans bigcup_sup |
| finset.v | bigcup_disjoint | bigcup_disjointP |
| finset.v | bigcap_min | subset_trans bigcap_inf |
| finset.v | trivIsetS | subsetP sub_in2 trivIsetP |
| finset.v | pblock_inj | can_in_inj pblockK |
| finset.v | le_fix_order | fix_order_small |
| prime.v | prime_gt0 | prime_gt1 ltnW |
| prime.v | odd_prime_gt2 | prime_gt1 odd_gt2 |
| prime.v | primes_uniq | sorted_uniq ltn_trans ltnn sorted_primes |
| prime.v | trunc_logP | trunc_log_bounds andP |
| prime.v | negnK | negbK |
| prime.v | part_gt0 | prodn_gt0 |
| prime.v | eq_partn | eq_in_partn |
| prime.v | partnNK | eq_partn negnK |
| prime.v | eq_pnat | eq_in_pnat |
| prime.v | pnatNK | eq_pnat negnK |
| prime.v | pi_ofM | primesM |
| prime.v | sub_pnat_coprime | sub_in_pnat in1W pnat_coprime |
| binomial.v | ffactn1 | muln1 |
| generic_quotient.v | repr_ofK | repr_ofK_subproof |
