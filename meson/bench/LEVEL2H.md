# Level 2 held-out candidates (mathcomp fingroup, ssralg, poly)

Lemmas whose proof only combines other lemmas, found by
`bench/level2.ml` (criterion in its header): a future first-order bench
(prove the lemma from the lemmas its proof cites).

| file | lemmas with a proof | candidates |
|---|---|---|
| fingroup.v | 468 | 81 |
| perm.v | 93 | 5 |
| morphism.v | 237 | 38 |
| automorphism.v | 56 | 8 |
| action.v | 327 | 27 |
| quotient.v | 168 | 47 |
| gproduct.v | 248 | 31 |
| presentation.v | 6 | 0 |
| ssralg.v | 600 | 133 |
| poly.v | 539 | 99 |

| file | lemma | cited lemmas |
|---|---|---|
| fingroup.v | eq_mulgV1 | esym divg_eq1 |
| fingroup.v | mulsgP | imset2P |
| fingroup.v | mulSg | imset2Sl |
| fingroup.v | mulgS | imset2Sr |
| fingroup.v | mulgSS | imset2S |
| fingroup.v | mulUg | imset2Ul |
| fingroup.v | mulgU | imset2Ur |
| fingroup.v | invUg | preimsetU |
| fingroup.v | invIg | preimsetI |
| fingroup.v | invDg | preimsetD |
| fingroup.v | invCg | preimsetC |
| fingroup.v | card_invg | card_preimset invg_inj |
| fingroup.v | set1gP | set1P |
| fingroup.v | lcoset1 | mul1g |
| fingroup.v | lcoset_inj | can_inj lcosetK |
| fingroup.v | rcoset1 | mulg1 |
| fingroup.v | rcoset_inj | can_inj rcosetK |
| fingroup.v | conjg_preim | can_imset_pre conjgK |
| fingroup.v | conjsg_inj | can_inj conjsgK |
| fingroup.v | conj0g | imset0 |
| fingroup.v | memJ_class | imset_f |
| fingroup.v | classS | imsetS |
| fingroup.v | class_set1 | imset_set1 |
| fingroup.v | mem_classes | imset_f |
| fingroup.v | memJ_class_support | imset2_f |
| fingroup.v | class_support_set1l | imset2_set1l |
| fingroup.v | class_support_set1r | imset2_set1r |
| fingroup.v | conjugatesS | imsetS |
| fingroup.v | conjugates_set1 | imset_set1 |
| fingroup.v | class_supportEl | curry_imset2l |
| fingroup.v | class_supportEr | curry_imset2r |
| fingroup.v | group_inj | val_inj |
| fingroup.v | congr_group | congr1 |
| fingroup.v | setI1g | setIidPl sub1G |
| fingroup.v | setIg1 | setIidPr sub1G |
| fingroup.v | mulG_subl | mulg_subl group1 |
| fingroup.v | mulG_subr | mulg_subr group1 |
| fingroup.v | mem_repr_rcoset | mem_repr rcoset_refl |
| fingroup.v | rcoset_repr | rcoset_eqP mem_repr_rcoset |
| fingroup.v | class1G | class1g group1 |
| fingroup.v | subgP | valP |
| fingroup.v | subg_inj | val_inj |
| fingroup.v | congr_subg | congr1 |
| fingroup.v | subg_oneP | val_inj mul1g |
| fingroup.v | subg_invP | val_inj mulVg |
| fingroup.v | subg_mulP | val_inj mulgA |
| fingroup.v | mulSGid | mulSgGid group1 |
| fingroup.v | mulGSid | mulGSgid group1 |
| fingroup.v | order_gt0 | cardG_gt0 |
| fingroup.v | coprimeSg | coprime_dvdl cardSg |
| fingroup.v | coprimegS | coprime_dvdr cardSg |
| fingroup.v | mem_gen | subsetP subset_gen |
| fingroup.v | genGidG | val_inj genGid |
| fingroup.v | gen_set_id | genGid group |
| fingroup.v | joinGC | val_inj joingC |
| fingroup.v | joinGA | val_inj joingA |
| fingroup.v | join1G | val_inj joing1G |
| fingroup.v | joinG1 | val_inj joingG1 |
| fingroup.v | comm_subG | subset_trans der1_subG commgSS |
| fingroup.v | cycle1 | genGid |
| fingroup.v | normG | normsP conjGid |
| fingroup.v | normsG | subset_trans normG |
| fingroup.v | norm_joinEl | normC comm_joingE |
| fingroup.v | norm_joinEr | normC comm_joingE |
| fingroup.v | class_norm | normsP classGidr |
| fingroup.v | class_support_norm | normsP class_supportGidr |
| fingroup.v | norms_gen | subset_trans nBA norm_gen B |
| fingroup.v | cent1id | cent1P |
| fingroup.v | centP | iffP bigcapP cent1P |
| fingroup.v | centsP | iffP subsetP centP |
| fingroup.v | cents_norm | subset_trans cent_sub |
| fingroup.v | centC | normC cents_norm |
| fingroup.v | cent_joinEl | norm_joinEl cents_norm |
| fingroup.v | cent_joinEr | norm_joinEr cents_norm |
| fingroup.v | norms_cent | subset_trans cent_norm |
| fingroup.v | centsS | subset_trans centS |
| fingroup.v | centSS | subset_trans centsS |
| fingroup.v | cycle_abelian | cents_cycle |
| fingroup.v | abelian1 | sub1G |
| fingroup.v | abelianS | centSS |
| fingroup.v | sub_abelian_cent2 | sub_abelian_cent subset_trans |
| perm.v | im_permV | can2_imset_pre permKV permK |
| perm.v | out_perm | contraNeq subsetP |
| perm.v | imset_perm1 | im_perm_on perm_on1 |
| perm.v | cast_perm_sym | canLR cast_permK |
| perm.v | cast_perm_inj | can_inj cast_permK |
| morphism.v | morphimEdom | morphimEsub |
| morphism.v | mem_morphpre | morphpreP |
| morphism.v | morphpre_sub | subsetIl |
| morphism.v | dom_ker | morphpreP |
| morphism.v | mker | kerP dom_ker |
| morphism.v | ker_rcoset | rcosetP rcoset_kerP |
| morphism.v | morphpre_inj | can_in_inj morphpreK |
| morphism.v | morphim_norms | subset_trans morphim_norm morphimS |
| morphism.v | morphim_subnorm | subset_trans morphimI setIS morphim_norm |
| morphism.v | morphim_cent1s | subset_trans morphim_cent1 morphimS |
| morphism.v | morphim_cents | subset_trans morphim_cent morphimS |
| morphism.v | morphim_subcent | subset_trans morphimI setIS morphim_cent |
| morphism.v | morphim_abelian | morphim_cents |
| morphism.v | morphpre_norms | subset_trans morphpre_norm morphpreS |
| morphism.v | ker_injm | trivgP |
| morphism.v | eq_morphim | eq_in_imset sub_in1 setIP |
| morphism.v | injm_idm | injmP |
| morphism.v | ker_idm | trivgP injm_idm |
| morphism.v | im_idm | morphim_idm |
| morphism.v | im_restrm | restrmEsub |
| morphism.v | ker_restrm | morphpre_restrm |
| morphism.v | ker_factm | morphpre_factm |
| morphism.v | invmE | factmE |
| morphism.v | injm_invm | can_in_inj injmP invmK |
| morphism.v | ker_invm | trivgP injm_invm |
| morphism.v | im_invm | morphim_invm |
| morphism.v | im_ifactm | morphim_ifactm |
| morphism.v | ker_ifactm | morphpre_ifactm |
| morphism.v | sub_isog | isom_isog f sub_isom |
| morphism.v | restr_isom | restr_isom_to |
| morphism.v | idm_isom | sub_isom im_idm G injm_idm |
| morphism.v | isog_refl | isom_isog idm_isom |
| morphism.v | isog_sym | idP isog_symr |
| morphism.v | injm_sgval | injmP in2W subg_inj |
| morphism.v | injm_subg | injmP can_in_inj subgK |
| morphism.v | ker_sgval | trivgP |
| morphism.v | ker_subg | trivgP |
| morphism.v | isog_subg | isom_isog isom_subg |
| automorphism.v | injm_autm | injmP in2W perm_inj |
| automorphism.v | ker_autm | trivgP injm_autm |
| automorphism.v | autE | perm_inE |
| automorphism.v | injm_conj | injmP in2W conjg_inj |
| automorphism.v | conj_isog | isom_isog conj_isom |
| automorphism.v | conj_autE | sub_in11 norm_conj_autE subsetP normG G |
| automorphism.v | char_refl | charP |
| automorphism.v | char_norm_trans | char_norms subset_trans |
| action.v | mem_setact | imset_f |
| action.v | card_setact | card_imset act_inj |
| action.v | mem_orbit | imset_f |
| action.v | astab_dom | setIP |
| action.v | astabs_dom | setIdP |
| action.v | subset_faithful | subset_trans setSI |
| action.v | reindex_acts | subsetP reindex_astabs |
| action.v | atrans_orbit | imset_f orbit_refl |
| action.v | acts_sum_card_orbit | orbit_partition card_partition |
| action.v | atrans_dvd_in | dvdn_trans atrans_dvd_index_in dvdn_indexg |
| action.v | orbit_sym | orbit_in_sym subsetT |
| action.v | orbit_trans | orbit_in_trans subsetT |
| action.v | orbit_eqP | orbit_in_eqP subsetT |
| action.v | orbit_transl | orbit_in_transl subsetT |
| action.v | orbit_act | orbit_act_in subsetT |
| action.v | orbit_actr | mem_orbit orbit_transl |
| action.v | orbit_eq_mem | sameP eqP orbit_eqP |
| action.v | subgroup_transitiveP | subgroup_transitivePin subsetT |
| action.v | actpermK | actpermE |
| action.v | im_restr_perm | im_perm_on restr_perm_on |
| action.v | Cayley_isom | faithful_isom faithfulR |
| action.v | Cayley_isog | isom_isog Cayley_isom |
| action.v | astab1Js | setP astab1P normP |
| action.v | afixJG | afixP normsP eqP |
| action.v | classes_partition | orbit_partition actsP groupJr |
| action.v | sum_card_class | acts_sum_card_orbit actsP groupJr |
| action.v | perm_prime_orbit | atransP perm_prime_atrans |
| quotient.v | repr_coset1 | repr_group |
| quotient.v | coset_reprK | coset_mem mem_repr_coset |
| quotient.v | coset_id | coset_mem mem_gen |
| quotient.v | repr_coset_norm | subsetP coset_norm mem_repr_coset |
| quotient.v | leq_quotient | leq_morphim |
| quotient.v | im_quotient | im_coset |
| quotient.v | quotient_setIpre | morphim_setIpre |
| quotient.v | quotientS | morphimS |
| quotient.v | quotient0 | morphim0 |
| quotient.v | quotient_set1 | morphim_set1 |
| quotient.v | quotient1 | morphim1 |
| quotient.v | quotientV | morphimV |
| quotient.v | quotientMl | morphimMl |
| quotient.v | quotientMr | morphimMr |
| quotient.v | quotientJ | morphimJ |
| quotient.v | quotientU | morphimU |
| quotient.v | quotientI | morphimI |
| quotient.v | quotientY | morphimY |
| quotient.v | quotient_homg | morphim_homg |
| quotient.v | quotientD | morphimD |
| quotient.v | quotientD1 | morphimD1 |
| quotient.v | quotient_class | morphim_class |
| quotient.v | classes_quotient | classes_morphim |
| quotient.v | sub_quotient_pre | sub_morphim_pre |
| quotient.v | quotient_gen | morphim_gen |
| quotient.v | quotientR | morphimR |
| quotient.v | quotient_norm | morphim_norm |
| quotient.v | quotient_norms | morphim_norms |
| quotient.v | quotient_subnorm | morphim_subnorm |
| quotient.v | quotient_normal | morphim_normal |
| quotient.v | quotient_cent1s | subset_trans quotientS quotient_cent1 |
| quotient.v | quotient_subcent1 | subset_trans quotientI setIS quotient_cent1 |
| quotient.v | quotient_cent | morphim_cent |
| quotient.v | quotient_cents | morphim_cents |
| quotient.v | quotient_abelian | morphim_abelian |
| quotient.v | quotient_subcent | morphim_subcent |
| quotient.v | cosetpre_cent | morphpre_cent |
| quotient.v | cosetpre_subcent | morphpre_subcent |
| quotient.v | restrm_quotientE | restrmEsub |
| quotient.v | quotient_isog | isom_isog quotient_isom |
| quotient.v | quotient1_isog | isom_isog quotient1_isom norms1 |
| quotient.v | quotmE | factmE |
| quotient.v | qisom_isog | isom_isog qisom_isom |
| quotient.v | coprime_morphl | coprime_dvdl dvdn_morphim |
| quotient.v | coprime_morphr | coprime_dvdr dvdn_morphim |
| quotient.v | dvdn_quotient | dvdn_morphim |
| quotient.v | index_quotient | index_morphim |
| gproduct.v | splitsP | set0Pn |
| gproduct.v | sdprodW | sdprodWpp pprodW |
| gproduct.v | sdprodWC | sdprodWpp pprodWC |
| gproduct.v | sdprodWY | sdprodWpp pprodWY |
| gproduct.v | cprodW | cprodWpp pprodW |
| gproduct.v | cprodWC | cprodWpp pprodWC |
| gproduct.v | cprodWY | cprodWpp pprodWY |
| gproduct.v | dprodW | dprodWsd sdprodW |
| gproduct.v | dprodWC | dprodWsd sdprodWC |
| gproduct.v | dprodWY | dprodWsd sdprodWY |
| gproduct.v | dprod_normal2 | dprodWcp cprod_normal2 |
| gproduct.v | bigdprodW | bigdprodWcp bigcprodW |
| gproduct.v | bigdprodWY | bigdprodWcp bigcprodWY |
| gproduct.v | quotient_pprod | morphim_pprod |
| gproduct.v | quotient_coprime_sdprod | morphim_coprime_sdprod |
| gproduct.v | quotient_cprod | morphim_cprod |
| gproduct.v | quotient_coprime_dprod | morphim_coprime_dprod |
| gproduct.v | sdprodmE | pprodmE |
| gproduct.v | sdprodmEl | pprodmEl |
| gproduct.v | sdprodmEr | pprodmEr |
| gproduct.v | cprodmE | pprodmE |
| gproduct.v | cprodmEl | pprodmEl |
| gproduct.v | cprodmEr | pprodmEr |
| gproduct.v | dprodmE | pprodmE |
| gproduct.v | dprodmEl | pprodmEl |
| gproduct.v | dprodmEr | pprodmEr |
| gproduct.v | morphim_dprodm | morphim_cprodm |
| gproduct.v | im_dprodm | im_cprodm |
| gproduct.v | morphim_dprodml | morphim_cprodml |
| gproduct.v | morphim_dprodmr | morphim_cprodmr |
| gproduct.v | ker_dprodm | ker_cprodm |
| ssralg.v | addrA | addrA |
| ssralg.v | addrC | addrC |
| ssralg.v | add0r | add0r |
| ssralg.v | addr0 | addr0 |
| ssralg.v | addrCA | addrCA |
| ssralg.v | addrAC | addrAC |
| ssralg.v | addrACA | addrACA |
| ssralg.v | mulr0n | mulr0n |
| ssralg.v | mulr1n | mulr1n |
| ssralg.v | mulr2n | mulr2n |
| ssralg.v | mulrS | mulrS |
| ssralg.v | mulrSr | mulrSr |
| ssralg.v | mulrb | mulrb |
| ssralg.v | mul0rn | mul0rn |
| ssralg.v | mulrnDl | mulrnDl |
| ssralg.v | mulrnDr | mulrnDr |
| ssralg.v | mulrnA | mulrnA |
| ssralg.v | mulrnAC | mulrnAC |
| ssralg.v | iter_addr | iter_addr |
| ssralg.v | iter_addr_0 | iter_addr_0 |
| ssralg.v | sumrMnl | sumrMnl |
| ssralg.v | sumrMnr | sumrMnr |
| ssralg.v | sumr_const | sumr_const |
| ssralg.v | sumr_const_nat | sumr_const_nat |
| ssralg.v | addNr | addNr |
| ssralg.v | addrN | addrN |
| ssralg.v | addKr | addKr |
| ssralg.v | addNKr | addNKr |
| ssralg.v | addrK | addrK |
| ssralg.v | addrNK | addrNK |
| ssralg.v | subKr | subKr |
| ssralg.v | addrI | addrI |
| ssralg.v | addIr | addIr |
| ssralg.v | subrI | subrI |
| ssralg.v | subIr | subIr |
| ssralg.v | opprK | opprK |
| ssralg.v | oppr_inj | oppr_inj |
| ssralg.v | oppr0 | oppr0 |
| ssralg.v | oppr_eq0 | oppr_eq0 |
| ssralg.v | subr0 | subr0 |
| ssralg.v | sub0r | sub0r |
| ssralg.v | opprB | opprB |
| ssralg.v | opprD | opprD |
| ssralg.v | addrKA | addrKA |
| ssralg.v | subrKA | subrKA |
| ssralg.v | addr0_eq | addr0_eq |
| ssralg.v | subr0_eq | subr0_eq |
| ssralg.v | subr_eq | subr_eq |
| ssralg.v | subr_eq0 | subr_eq0 |
| ssralg.v | addr_eq0 | addr_eq0 |
| ssralg.v | eqr_opp | eqr_opp |
| ssralg.v | eqr_oppLR | eqr_oppLR |
| ssralg.v | mulNrn | mulNrn |
| ssralg.v | mulrnBl | mulrnBl |
| ssralg.v | mulrnBr | mulrnBr |
| ssralg.v | sumrN | sumrN |
| ssralg.v | sumrB | sumrB |
| ssralg.v | telescope_sumr | telescope_sumr |
| ssralg.v | telescope_sumr_eq | telescope_sumr_eq |
| ssralg.v | zmod_closedN | zmod_closedN |
| ssralg.v | mulr_suml | big_distrl |
| ssralg.v | mulr_sumr | big_distrr |
| ssralg.v | natrD | mulrnDr |
| ssralg.v | expr_sum | big_morph exprD |
| ssralg.v | commr_nat | commrMn commr1 |
| ssralg.v | natr_prod | big_morph natrM |
| ssralg.v | oner_eq0 | negbTE oner_neq0 |
| ssralg.v | pFrobenius_autM_comm | exprMn_comm |
| ssralg.v | natrB | mulrnBr |
| ssralg.v | commrN1 | commrN commr1 |
| ssralg.v | commrB | commrD commrN |
| ssralg.v | commr_sign | commrX commrN1 |
| ssralg.v | sqrrN | mulrNN |
| ssralg.v | lreg_sign | lregX lregN lreg1 |
| ssralg.v | scaler_suml | big_morph scalerDl scale0r |
| ssralg.v | scaler_sumr | big_endo scalerDr scaler0 F |
| ssralg.v | subsemimod_closedB | subsemimod_closed_submod submod_closedB |
| ssralg.v | subsemialg_closedBM | subsemialg_closed_subalg subalg_closedBM |
| ssralg.v | raddfN | raddfN |
| ssralg.v | raddfB | raddfB |
| ssralg.v | raddf_inj | raddf_inj |
| ssralg.v | raddfMNn | raddfMNn |
| ssralg.v | rmorph0 | raddf0 |
| ssralg.v | rmorphD | raddfD |
| ssralg.v | rmorphMn | raddfMn |
| ssralg.v | rmorph_sum | raddf_sum |
| ssralg.v | rmorphism_monoidP | monoid_morphism_subproof |
| ssralg.v | rmorph_prod | big_morph f rmorphM rmorph1 |
| ssralg.v | rmorphN | raddfN |
| ssralg.v | rmorphB | raddfB |
| ssralg.v | rmorphMNn | raddfMNn |
| ssralg.v | rmorphMsign | raddfMsign |
| ssralg.v | linear0 | raddf0 |
| ssralg.v | linearD | raddfD |
| ssralg.v | linearMn | raddfMn |
| ssralg.v | linear_sum | raddf_sum |
| ssralg.v | linearZ_LR | semi_linear_subproof |
| ssralg.v | linearN | raddfN |
| ssralg.v | linearB | raddfB |
| ssralg.v | linearMNn | raddfMNn |
| ssralg.v | linearZZ | linearZ_LR |
| ssralg.v | semilinearPZ | semilinearP |
| ssralg.v | linearPZ | linearP |
| ssralg.v | scalarZ | linearZ_LR |
| ssralg.v | semiscalarP | semilinearP |
| ssralg.v | scalarP | linearP |
| ssralg.v | mulrCA | mulmCA |
| ssralg.v | mulrAC | mulmAC |
| ssralg.v | mulrACA | mulmACA |
| ssralg.v | exprMn | exprMn_comm mulrC |
| ssralg.v | prodr_undup_exp_count | big_undup_iterop_count |
| ssralg.v | divrr | divrr_subproof |
| ssralg.v | mulVr | mulVr_subproof |
| ssralg.v | invr_out | invr_out_subproof |
| ssralg.v | mulrI | can_inj mulKr |
| ssralg.v | mulIr | can_inj mulrK |
| ssralg.v | invr_inj | inv_inj invrK |
| ssralg.v | divrI | mulrI inj_comp invr_inj |
| ssralg.v | unitrM | unitrM_comm mulrC |
| ssralg.v | divr1_eq | mulr1_eq invr_inj |
| ssralg.v | same_env_sym | fsym |
| ssralg.v | sqrf_eq0 | expf_eq0 |
| ssralg.v | divfI | mulfI inj_comp invr_inj |
| ssralg.v | fmorph_eq | inj_eq fmorph_inj |
| ssralg.v | scalerI | can_inj scalerK |
| ssralg.v | rpred0D | nmod_closed_subproof |
| ssralg.v | rpred1M | conj rpred1 rpredM |
| ssralg.v | submodClosedP | subsemimod_closed_submod subsemimodClosedP |
| ssralg.v | subalgClosedP | subsemialg_closed_subalg subsemialgClosedP |
| ssralg.v | unitrN | rpredN |
| ssralg.v | val1 | rmorph1 |
| ssralg.v | valM | rmorphM |
| ssralg.v | valM1 | valM_subproof |
| poly.v | poly_inj | val_inj |
| poly.v | polyC_inj | can_inj polyCK |
| poly.v | polyseqK | poly_inj PolyK valP |
| poly.v | lead_coef0 | lead_coefC |
| poly.v | nil_poly | size_poly_eq0 |
| poly.v | coefD | coef_add_poly |
| poly.v | coefMn | raddfMn coefp |
| poly.v | coef_sum | raddf_sum coefp k |
| poly.v | polyCMn | raddfMn |
| poly.v | lead_coef1 | lead_coefC |
| poly.v | coefM | coef_mul_poly |
| poly.v | coefMr | coef_mul_poly_rev |
| poly.v | coef0_prod | rmorph_prod coefp |
| poly.v | polyC_exp | rmorphXn |
| poly.v | polyC_natr | rmorph_nat |
| poly.v | commr_polyXn | commrX commr_polyX |
| poly.v | horner_sum | raddf_sum horner_eval |
| poly.v | hornerMn | raddfMn horner_eval |
| poly.v | polyOverS | all_nthP S1p |
| poly.v | deriv0 | linear0 |
| poly.v | derivD | linearD |
| poly.v | derivMn | linearMn |
| poly.v | derivZ | linearZ |
| poly.v | derivSn | iterSr |
| poly.v | derivnD | linearD |
| poly.v | derivnMn | linearMn |
| poly.v | derivnZ | linearZZ |
| poly.v | nderivnD | linearD |
| poly.v | nderivnMn | linearMn |
| poly.v | nderivnZ | linearZZ |
| poly.v | monicP | eqP |
| poly.v | monic1 | eqP lead_coef1 |
| poly.v | monicX | eqP lead_coefX |
| poly.v | monicXn | eqP lead_coefXn |
| poly.v | monic_exp | rpredX |
| poly.v | monic_prod | rpred_prod |
| poly.v | monicXaddC | eqP lead_coefXaddC |
| poly.v | rootP | eqP |
| poly.v | rootPt | idP |
| poly.v | rootPf | negPf |
| poly.v | coefN | coef_opp_poly |
| poly.v | polyCN | raddfN |
| poly.v | polyCB | raddfB |
| poly.v | size_Xn_sub_1 | size_XnsubC |
| poly.v | deriv_is_linear | linearP |
| poly.v | derivN | linearN |
| poly.v | derivB | linearB |
| poly.v | derivMNn | linearMNn |
| poly.v | derivn_is_linear | linearP |
| poly.v | nderivn_is_linear | linearP |
| poly.v | derivnB | linearB |
| poly.v | derivnMNn | linearMNn |
| poly.v | derivnN | linearN |
| poly.v | nderivnB | linearB |
| poly.v | nderivnMNn | linearMNn |
| poly.v | nderivnN | linearN |
| poly.v | monicXsubC | eqP lead_coefXsubC |
| poly.v | monic_prod_XsubC | monic_prod monicXsubC |
| poly.v | lead_coef_prod_XsubC | eqP monic_prod_XsubC |
| poly.v | monic_Xn_sub_1 | monicXnsubC |
| poly.v | prim_expr_mod | expr_mod prim_expr_order |
| poly.v | size_map_poly_id0 | size_poly_eq |
| poly.v | coef_map | coef_map_id0 raddf0 f |
| poly.v | map_Poly | map_Poly_id0 raddf0 f |
| poly.v | map_poly_comp | map_poly_comp_id0 raddf0 f |
| poly.v | lead_coef_map_eq | lead_coef_map_id0 raddf0 f |
| poly.v | map_poly_is_zmod_morphism | raddfB |
| poly.v | map_poly_is_additive | raddfB |
| poly.v | horner_is_linear | linearP |
| poly.v | horner_algC | horner_morphC |
| poly.v | horner_algX | horner_morphX |
| poly.v | size_map_polyC | size_map_inj_poly polyC_inj |
| poly.v | comp_polyCr | horner_map |
| poly.v | comp_poly0 | raddf0 |
| poly.v | comp_polyD | raddfD |
| poly.v | comp_polyZ | linearZZ |
| poly.v | comp_poly_is_linear | linearP |
| poly.v | comp_polyB | raddfB |
| poly.v | size_even_poly | size_poly |
| poly.v | size_odd_poly | size_poly |
| poly.v | size_take_poly | size_poly |
| poly.v | coef_take_poly | coef_poly |
| poly.v | take_poly_sum | linear_sum |
| poly.v | take_poly0l | size_poly_leq0P size_take_poly |
| poly.v | take_poly0r | linear0 |
| poly.v | drop_poly_sum | linear_sum |
| poly.v | drop_poly0r | linear0 |
| poly.v | even_poly_is_linear | linearP |
| poly.v | odd_poly_is_linear | linearP |
| poly.v | take_poly_is_linear | linearP |
| poly.v | drop_poly_is_linear | linearP |
| poly.v | horner_exp | rmorphXn horner_eval |
| poly.v | horner_prod | rmorph_prod horner_eval |
| poly.v | comp_polyM | rmorphM |
| poly.v | horner_eval_is_linear | linearP |
| poly.v | lead_coef_prod | big_morph lead_coef1 lead_coefM |
| poly.v | map_poly_com | map_comm_poly mulrC |
| poly.v | closed_rootP | PreClosedField.closed_rootP |
| poly.v | closed_nonrootP | PreClosedField.closed_nonrootP |
