From Meson.bench.boot Require Import Pass2.
Elpi boot_pass2 "mathcomp.boot.finset.set_type_ind".
Elpi boot_pass2 "mathcomp.boot.finset.finset.unlock".
Elpi boot_pass2 "mathcomp.boot.finset.pred_of_set.unlock".
Elpi boot_pass2 "mathcomp.boot.finset.in_set" "mathcomp.boot.finfun.ffunE".
Elpi boot_pass2 "mathcomp.boot.finset.setP" "mathcomp.boot.finfun.ffunP" "mathcomp.boot.eqtype.val_inj".
Elpi boot_pass2 "mathcomp.boot.finset.in_setT" "mathcomp.boot.finset.in_set" "Corelib.ssr.ssrbool.is_true_true".
Elpi boot_pass2 "mathcomp.boot.finset.eq_finset" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.set1.unlock".
Elpi boot_pass2 "mathcomp.boot.finset.eqEsubset" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.finset.setP" "mathcomp.boot.fintype.subset_eqP".
Elpi boot_pass2 "mathcomp.boot.finset.subEproper" "Corelib.ssr.ssrbool.andbT" "Corelib.ssr.ssrbool.andb_orr" "mathcomp.boot.finset.eqEsubset" "Corelib.ssr.ssrbool.orbN".
Elpi boot_pass2 "mathcomp.boot.finset.eqVproper" "mathcomp.boot.eqtype.predU1P" "mathcomp.boot.finset.subEproper".
Elpi boot_pass2 "mathcomp.boot.finset.properEneq" "Corelib.ssr.ssrbool.andbC" "Corelib.ssr.ssrbool.andbN" "Corelib.ssr.ssrbool.andb_orr" "mathcomp.boot.finset.eqEsubset" "Corelib.ssr.ssrbool.negb_and".
Elpi boot_pass2 "mathcomp.boot.finset.proper_neq" "Corelib.ssr.ssrbool.andP" "mathcomp.boot.finset.properEneq".
Elpi boot_pass2 "mathcomp.boot.finset.eqEproper" "Corelib.ssr.ssrbool.andbN" "Corelib.ssr.ssrbool.andb_orr" "mathcomp.boot.finset.eqEsubset" "Corelib.ssr.ssrbool.negbK" "Corelib.ssr.ssrbool.negb_and".
Elpi boot_pass2 "mathcomp.boot.finset.eqEcard" "Corelib.ssr.ssrbool.andb_id2l" "mathcomp.boot.finset.eqEsubset" "mathcomp.boot.ssrnat.geq_leqif" "mathcomp.boot.fintype.subset_leqif_card".
Elpi boot_pass2 "mathcomp.boot.finset.properEcard" "Corelib.ssr.ssrbool.andbC" "mathcomp.boot.finset.eqEcard" "mathcomp.boot.ssrnat.ltnNge" "mathcomp.boot.finset.properEneq".
Elpi boot_pass2 "mathcomp.boot.finset.subset_leqif_cards" "mathcomp.boot.finset.eqEsubset" "mathcomp.boot.fintype.subset_leqif_card".
Elpi boot_pass2 "mathcomp.boot.finset.sub0set" "mathcomp.boot.finset.in_set" "mathcomp.boot.fintype.subsetP".
Elpi boot_pass2 "mathcomp.boot.finset.subset0" "Corelib.ssr.ssrbool.andbT" "mathcomp.boot.finset.eqEsubset" "mathcomp.boot.finset.sub0set".
Elpi boot_pass2 "mathcomp.boot.finset.proper0" "mathcomp.boot.fintype.properE" "mathcomp.boot.finset.sub0set" "mathcomp.boot.finset.subset0".
Elpi boot_pass2 "mathcomp.boot.finset.subset_neq0" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.finset.proper0" "mathcomp.boot.fintype.proper_sub_trans".
Elpi boot_pass2 "mathcomp.boot.finset.set_enum" "mathcomp.boot.finset.in_set" "mathcomp.boot.fintype.mem_enum" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.enum_set0" "mathcomp.boot.fintype.enum0" "mathcomp.boot.fintype.eq_enum" "mathcomp.boot.finset.in_set".
Elpi boot_pass2 "mathcomp.boot.finset.subsetT" "mathcomp.boot.finset.in_set" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.fintype.subsetP".
Elpi boot_pass2 "mathcomp.boot.finset.subsetT_hint" "mathcomp.boot.finset.in_set" "mathcomp.boot.fintype.pred0P" "Corelib.ssr.ssrbool.simpl_predE".
Elpi boot_pass2 "mathcomp.boot.finset.subTset" "mathcomp.boot.finset.eqEsubset" "mathcomp.boot.finset.subsetT".
Elpi boot_pass2 "mathcomp.boot.finset.properT" "Corelib.ssr.ssrbool.andbT" "mathcomp.boot.finset.properEneq" "mathcomp.boot.finset.subsetT".
Elpi boot_pass2 "mathcomp.boot.finset.enum_setT" "mathcomp.boot.fintype.enumT" "mathcomp.boot.fintype.eq_enum" "mathcomp.boot.finset.in_set".
Elpi boot_pass2 "mathcomp.boot.finset.in_set1" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.set1.unlock".
Elpi boot_pass2 "mathcomp.boot.finset.inE" "mathcomp.boot.seq.inE" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.in_set1".
Elpi boot_pass2 "mathcomp.boot.finset.set1_inj" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.finset.set11" "mathcomp.boot.finset.set1P".
Elpi boot_pass2 "mathcomp.boot.finset.enum_set1" "mathcomp.boot.fintype.enum1" "mathcomp.boot.fintype.eq_enum" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.set1.unlock".
Elpi boot_pass2 "mathcomp.boot.finset.in_setU1" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.in_set1".
Elpi boot_pass2 "mathcomp.boot.finset.set_seq1" "mathcomp.boot.finset.enum_set1" "mathcomp.boot.finset.set_enum".
Elpi boot_pass2 "mathcomp.boot.finset.set_cons" "mathcomp.boot.seq.in_cons" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.in_set1" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.setU11" "mathcomp.boot.eqtype.eq_refl" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.in_set1" "Corelib.ssr.ssrbool.is_true_true".
Elpi boot_pass2 "mathcomp.boot.finset.setU1r" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.in_set1" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.eqtype.predU1r".
Elpi boot_pass2 "mathcomp.boot.finset.set1Ul" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.in_set1" "Corelib.ssr.ssrbool.is_true_true".
Elpi boot_pass2 "mathcomp.boot.finset.set1Ur" "mathcomp.boot.eqtype.eq_refl" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.in_set1" "Corelib.ssr.ssrbool.is_true_true" "Corelib.ssr.ssrbool.orbT".
Elpi boot_pass2 "mathcomp.boot.finset.in_setC1" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.in_set1".
Elpi boot_pass2 "mathcomp.boot.finset.setC11" "mathcomp.boot.eqtype.eq_refl" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.in_set1".
Elpi boot_pass2 "mathcomp.boot.finset.in_setD1" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.in_set1".
Elpi boot_pass2 "mathcomp.boot.finset.setD11" "mathcomp.boot.eqtype.eq_refl" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.in_set1".
Elpi boot_pass2 "mathcomp.boot.finset.setD1K" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.in_set1" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.setU1K" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.in_set1" "Corelib.ssr.ssrbool.negPf" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.in_set2" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.in_set1".
Elpi boot_pass2 "mathcomp.boot.finset.set21" "mathcomp.boot.eqtype.eq_refl" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.in_set1" "Corelib.ssr.ssrbool.is_true_true".
Elpi boot_pass2 "mathcomp.boot.finset.set22" "mathcomp.boot.eqtype.eq_refl" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.in_set1" "Corelib.ssr.ssrbool.is_true_true" "Corelib.ssr.ssrbool.orbT".
Elpi boot_pass2 "mathcomp.boot.finset.setUC" "mathcomp.boot.finset.in_set" "Corelib.ssr.ssrbool.orbC" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.setUS" "mathcomp.boot.finset.in_set" "mathcomp.boot.fintype.subsetP".
Elpi boot_pass2 "mathcomp.boot.finset.setSU" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.finset.setUC" "mathcomp.boot.finset.setUS".
Elpi boot_pass2 "mathcomp.boot.finset.set0U" "mathcomp.boot.finset.in_set" "Corelib.ssr.ssrbool.orFb" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.setUA" "mathcomp.boot.finset.in_set" "Corelib.ssr.ssrbool.orbA" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.setTU" "mathcomp.boot.finset.in_set" "Corelib.ssr.ssrbool.orTb" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.setUid" "mathcomp.boot.finset.in_set" "Corelib.ssr.ssrbool.orbb" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.setUUl" "mathcomp.boot.finset.setUA" "mathcomp.boot.finset.setUAC" "mathcomp.boot.finset.setUid".
Elpi boot_pass2 "mathcomp.boot.finset.setUUr" "mathcomp.boot.finset.setUC" "mathcomp.boot.finset.setUUl".
Elpi boot_pass2 "mathcomp.boot.finset.setIdE" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.setIC" "Corelib.ssr.ssrbool.andbC" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.setIS" "mathcomp.boot.finset.in_set" "mathcomp.boot.fintype.subsetP".
Elpi boot_pass2 "mathcomp.boot.finset.setSI" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.finset.setIC" "mathcomp.boot.finset.setIS".
Elpi boot_pass2 "mathcomp.boot.finset.setTI" "Corelib.ssr.ssrbool.andTb" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.set0I" "Corelib.ssr.ssrbool.andFb" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.setIA" "Corelib.ssr.ssrbool.andbA" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.setIid" "Corelib.ssr.ssrbool.andbb" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.setIIl" "mathcomp.boot.finset.setIA" "mathcomp.boot.finset.setIAC" "mathcomp.boot.finset.setIid".
Elpi boot_pass2 "mathcomp.boot.finset.setIIr" "mathcomp.boot.finset.setIC" "mathcomp.boot.finset.setIIl".
Elpi boot_pass2 "mathcomp.boot.finset.setIUr" "Corelib.ssr.ssrbool.andb_orr" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.setIUl" "Corelib.ssr.ssrbool.andb_orl" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.setUIr" "mathcomp.boot.finset.in_set" "Corelib.ssr.ssrbool.orb_andr" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.setUIl" "mathcomp.boot.finset.in_set" "Corelib.ssr.ssrbool.orb_andl" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.setUK" "mathcomp.boot.finset.in_set" "Corelib.ssr.ssrbool.orbK" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.setKU" "mathcomp.boot.finset.in_set" "Corelib.ssr.ssrbool.orKb" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.setIK" "Corelib.ssr.ssrbool.andbK" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.setKI" "Corelib.ssr.ssrbool.andKb" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.setCK" "mathcomp.boot.finset.in_set" "Corelib.ssr.ssrbool.negbK" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.subsets_disjoint" "mathcomp.boot.fintype.eq_disjoint_r" "mathcomp.boot.finset.in_set" "Corelib.ssr.ssrbool.in_simpl" "mathcomp.boot.fintype.subset_disjoint".
Elpi boot_pass2 "mathcomp.boot.finset.disjoints_subset" "mathcomp.boot.finset.setCK" "mathcomp.boot.finset.subsets_disjoint".
Elpi boot_pass2 "mathcomp.boot.finset.powersetCE" "mathcomp.boot.finset.disjoints_subset" "mathcomp.boot.finset.in_set".
Elpi boot_pass2 "mathcomp.boot.finset.setCS" "mathcomp.boot.fintype.disjoint_sym" "mathcomp.boot.finset.setCK" "mathcomp.boot.finset.subsets_disjoint".
Elpi boot_pass2 "mathcomp.boot.finset.setCU" "mathcomp.boot.finset.in_set" "Corelib.ssr.ssrbool.negb_or" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.setCI" "mathcomp.boot.finset.in_set" "Corelib.ssr.ssrbool.negb_and" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.setUCr" "mathcomp.boot.finset.in_set" "Corelib.ssr.ssrbool.orbN" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.setICr" "Corelib.ssr.ssrbool.andbN" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.setC0" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.properC" "mathcomp.boot.fintype.properE" "mathcomp.boot.finset.setCS".
Elpi boot_pass2 "mathcomp.boot.finset.setDE" "Corelib.ssr.ssrbool.andbC" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.setSD" "mathcomp.boot.finset.setDE" "mathcomp.boot.finset.setSI".
Elpi boot_pass2 "mathcomp.boot.finset.setDS" "mathcomp.boot.finset.setCS" "mathcomp.boot.finset.setDE" "mathcomp.boot.finset.setIS".
Elpi boot_pass2 "mathcomp.boot.finset.setD0" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.set0D" "Corelib.ssr.ssrbool.andbF" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.setDT" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.setTD" "Corelib.ssr.ssrbool.andbT" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.setDv" "Corelib.ssr.ssrbool.andNb" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.setCD" "mathcomp.boot.finset.setCI" "mathcomp.boot.finset.setCK" "mathcomp.boot.finset.setDE".
Elpi boot_pass2 "mathcomp.boot.finset.setID" "mathcomp.boot.finset.setDE" "mathcomp.boot.finset.setIT" "mathcomp.boot.finset.setIUr" "mathcomp.boot.finset.setUCr".
Elpi boot_pass2 "mathcomp.boot.finset.setDUl" "mathcomp.boot.finset.setDE" "mathcomp.boot.finset.setIUl".
Elpi boot_pass2 "mathcomp.boot.finset.setDUr" "mathcomp.boot.finset.setCU" "mathcomp.boot.finset.setDE" "mathcomp.boot.finset.setIIr".
Elpi boot_pass2 "mathcomp.boot.finset.setDIl" "mathcomp.boot.finset.setDE" "mathcomp.boot.finset.setIIl".
Elpi boot_pass2 "mathcomp.boot.finset.setIDA" "mathcomp.boot.finset.setDE" "mathcomp.boot.finset.setIA".
Elpi boot_pass2 "mathcomp.boot.finset.setIDAC" "mathcomp.boot.finset.setDE" "mathcomp.boot.finset.setIAC".
Elpi boot_pass2 "mathcomp.boot.finset.setDIr" "mathcomp.boot.finset.setCI" "mathcomp.boot.finset.setDE" "mathcomp.boot.finset.setIUr".
Elpi boot_pass2 "mathcomp.boot.finset.setDDl" "mathcomp.boot.finset.setCU" "mathcomp.boot.finset.setDE" "mathcomp.boot.finset.setIA".
Elpi boot_pass2 "mathcomp.boot.finset.setDDr" "mathcomp.boot.finset.setCI" "mathcomp.boot.finset.setCK" "mathcomp.boot.finset.setDE" "mathcomp.boot.finset.setIUr".
Elpi boot_pass2 "mathcomp.boot.finset.powersetS" "Corelib.ssr.ssrbool.idP" "mathcomp.boot.finset.in_set" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.finset.powersetE" "mathcomp.boot.fintype.subsetP" "mathcomp.boot.fintype.subset_trans" "mathcomp.boot.fintype.subxx_hint".
Elpi boot_pass2 "mathcomp.boot.finset.powerset0" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setP" "mathcomp.boot.finset.subset0" "mathcomp.boot.finset.set1.unlock".
Elpi boot_pass2 "mathcomp.boot.finset.powersetT" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setP" "mathcomp.boot.finset.subsetT".
Elpi boot_pass2 "mathcomp.boot.finset.setI_powerset" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.sum1dep_card" "mathcomp.boot.finset.cardsE" "mathcomp.boot.bigop.sum1_card".
Elpi boot_pass2 "mathcomp.boot.finset.sum_nat_cond_const" "mathcomp.boot.finset.cardsE" "mathcomp.boot.bigop.sum_nat_const".
Elpi boot_pass2 "mathcomp.boot.finset.cards0" "mathcomp.boot.fintype.card0" "mathcomp.boot.finset.cardsE".
Elpi boot_pass2 "mathcomp.boot.finset.cards_eq0" "mathcomp.boot.finset.cards0" "mathcomp.boot.finset.eqEcard" "mathcomp.boot.eqtype.eq_sym" "mathcomp.boot.ssrnat.leqn0" "mathcomp.boot.finset.sub0set".
Elpi boot_pass2 "mathcomp.boot.finset.set0_Nexists" "mathcomp.boot.fintype.existsP" "Corelib.ssr.ssrbool.negbK" "Corelib.ssr.ssrbool.sameP" "mathcomp.boot.finset.set0Pn".
Elpi boot_pass2 "mathcomp.boot.finset.cards0_eq" "mathcomp.boot.fintype.card0_eq" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.cards1" "mathcomp.boot.fintype.card1" "mathcomp.boot.finset.cardsE" "mathcomp.boot.finset.set1.unlock".
Elpi boot_pass2 "mathcomp.boot.finset.cardsUI" "mathcomp.boot.fintype.cardUI" "mathcomp.boot.finset.cardsE".
Elpi boot_pass2 "mathcomp.boot.finset.cardsID" "mathcomp.boot.fintype.cardID" "mathcomp.boot.finset.cardsE".
Elpi boot_pass2 "mathcomp.boot.finset.cardsU1" "mathcomp.boot.fintype.cardU1" "mathcomp.boot.fintype.eq_card" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.in_set1" "Corelib.ssr.ssrbool.in_simpl".
Elpi boot_pass2 "mathcomp.boot.finset.cards2" "mathcomp.boot.fintype.card2" "mathcomp.boot.fintype.eq_card" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.in_set1" "Corelib.ssr.ssrbool.in_simpl".
Elpi boot_pass2 "mathcomp.boot.finset.cardsC1" "mathcomp.boot.fintype.cardC1" "mathcomp.boot.fintype.eq_card" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.in_set1" "Corelib.ssr.ssrbool.in_simpl".
Elpi boot_pass2 "mathcomp.boot.finset.cardsD1" "mathcomp.boot.fintype.cardD1" "mathcomp.boot.fintype.eq_card" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.in_set1" "Corelib.ssr.ssrbool.in_simpl".
Elpi boot_pass2 "mathcomp.boot.finset.subsetIl" "Corelib.ssr.ssrbool.andP" "mathcomp.boot.finset.in_set" "mathcomp.boot.fintype.subsetP".
Elpi boot_pass2 "mathcomp.boot.finset.subsetIr" "Corelib.ssr.ssrbool.andP" "mathcomp.boot.finset.in_set" "mathcomp.boot.fintype.subsetP".
Elpi boot_pass2 "mathcomp.boot.finset.subsetUl" "mathcomp.boot.finset.in_set" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.fintype.subsetP".
Elpi boot_pass2 "mathcomp.boot.finset.subsetUr" "mathcomp.boot.finset.in_set" "Corelib.ssr.ssrbool.is_true_true" "Corelib.ssr.ssrbool.orbC" "mathcomp.boot.fintype.subsetP".
Elpi boot_pass2 "mathcomp.boot.finset.subsetDl" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.finset.setDE" "mathcomp.boot.finset.subsetIl".
Elpi boot_pass2 "mathcomp.boot.finset.subsetDr" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.finset.setDE" "mathcomp.boot.finset.subsetIr".
Elpi boot_pass2 "mathcomp.boot.finset.sub1set" "mathcomp.boot.fintype.eq_subset" "mathcomp.boot.finset.in_set1" "Corelib.ssr.ssrbool.in_simpl" "mathcomp.boot.fintype.subset_pred1".
Elpi boot_pass2 "mathcomp.boot.finset.subset1" "Corelib.ssr.ssrbool.andbC" "mathcomp.boot.finset.cards0_eq" "mathcomp.boot.finset.cards1" "mathcomp.boot.finset.cards_eq0" "mathcomp.boot.finset.eqEcard" "Corelib.ssr.ssrbool.orbC" "mathcomp.boot.finset.sub0set".
Elpi boot_pass2 "mathcomp.boot.finset.powerset1" "mathcomp.boot.finset.in_set" "Corelib.ssr.ssrbool.orbC" "mathcomp.boot.finset.setP" "mathcomp.boot.finset.subset1" "mathcomp.boot.finset.set1.unlock".
Elpi boot_pass2 "mathcomp.boot.finset.cardsDS" "mathcomp.boot.finset.cardsD" "mathcomp.boot.finset.setIidPr".
Elpi boot_pass2 "mathcomp.boot.finset.subIset" "Corelib.ssr.ssrbool.is_true_true" "Corelib.ssr.ssrbool.orP" "mathcomp.boot.finset.subsetIl" "mathcomp.boot.finset.subsetIr" "mathcomp.boot.fintype.subset_trans".
Elpi boot_pass2 "mathcomp.boot.finset.subsetI" "Corelib.ssr.ssrbool.contraNF" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.eqtype.eq_refl" "Corelib.ssr.ssrbool.sameP" "mathcomp.boot.finset.setIA" "mathcomp.boot.finset.setIAC" "mathcomp.boot.finset.setIIl" "mathcomp.boot.finset.setIidPl".
Elpi boot_pass2 "mathcomp.boot.finset.subsetIidl" "mathcomp.boot.finset.subsetI" "mathcomp.boot.fintype.subxx".
Elpi boot_pass2 "mathcomp.boot.finset.subsetIidr" "mathcomp.boot.finset.setIC" "mathcomp.boot.finset.subsetIidl".
Elpi boot_pass2 "mathcomp.boot.finset.powersetI" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setP" "mathcomp.boot.finset.subsetI".
Elpi boot_pass2 "mathcomp.boot.finset.subUset" "mathcomp.boot.finset.setCS" "mathcomp.boot.finset.setCU" "mathcomp.boot.finset.subsetI".
Elpi boot_pass2 "mathcomp.boot.finset.subsetU" "mathcomp.boot.finset.setCS" "mathcomp.boot.finset.setCU" "mathcomp.boot.finset.subIset".
Elpi boot_pass2 "mathcomp.boot.finset.subsetD" "mathcomp.boot.finset.disjoints_subset" "mathcomp.boot.finset.setDE" "mathcomp.boot.finset.subsetI".
Elpi boot_pass2 "mathcomp.boot.finset.subDset" "mathcomp.boot.finset.in_set" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.fintype.subsetP".
Elpi boot_pass2 "mathcomp.boot.finset.setU_eq0" "mathcomp.boot.finset.subUset" "mathcomp.boot.finset.subset0".
Elpi boot_pass2 "mathcomp.boot.finset.setD_eq0" "mathcomp.boot.finset.setU0" "mathcomp.boot.finset.subDset" "mathcomp.boot.finset.subset0".
Elpi boot_pass2 "mathcomp.boot.finset.setI_eq0" "mathcomp.boot.finset.disjoints_subset" "mathcomp.boot.finset.setCK" "mathcomp.boot.finset.setDE" "mathcomp.boot.finset.setD_eq0".
Elpi boot_pass2 "mathcomp.boot.finset.eq0_subset" "mathcomp.boot.finset.setICr" "mathcomp.boot.finset.subset0" "mathcomp.boot.finset.subsetI".
Elpi boot_pass2 "mathcomp.boot.finset.disjoint_setI0" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.finset.setI_eq0".
Elpi boot_pass2 "mathcomp.boot.finset.subsetC_disjoint" "mathcomp.boot.eqtype.contra_neqN" "mathcomp.boot.finset.disjoint_setI0" "mathcomp.boot.eqtype.eqP" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.finset.subset0" "mathcomp.boot.finset.subsetI".
Elpi boot_pass2 "mathcomp.boot.finset.subsetD1" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setDE" "mathcomp.boot.finset.sub1set" "mathcomp.boot.finset.subsetC" "mathcomp.boot.finset.subsetI".
Elpi boot_pass2 "mathcomp.boot.finset.properD1" "mathcomp.boot.eqtype.eq_refl" "mathcomp.boot.finset.in_setD1" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.fintype.properE" "mathcomp.boot.finset.subsetDl" "mathcomp.boot.fintype.subsetPn".
Elpi boot_pass2 "mathcomp.boot.finset.properIr" "Corelib.ssr.ssrbool.is_true_true" "Corelib.ssr.ssrbool.negb_and" "mathcomp.boot.fintype.properE" "mathcomp.boot.finset.subsetI" "mathcomp.boot.finset.subsetIr".
Elpi boot_pass2 "mathcomp.boot.finset.properIl" "Corelib.ssr.ssrbool.is_true_true" "Corelib.ssr.ssrbool.negb_and" "Corelib.ssr.ssrbool.orbT" "mathcomp.boot.fintype.properE" "mathcomp.boot.finset.subsetI" "mathcomp.boot.finset.subsetIl".
Elpi boot_pass2 "mathcomp.boot.finset.properUr" "Corelib.ssr.ssrbool.andbT" "mathcomp.boot.fintype.properE" "mathcomp.boot.finset.subUset" "mathcomp.boot.finset.subsetUr" "mathcomp.boot.fintype.subxx".
Elpi boot_pass2 "mathcomp.boot.finset.properUl" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.finset.properUr" "mathcomp.boot.finset.setUC".
Elpi boot_pass2 "mathcomp.boot.finset.properIset" "Corelib.ssr.ssrbool.is_true_true" "Corelib.ssr.ssrbool.orP" "mathcomp.boot.fintype.sub_proper_trans" "mathcomp.boot.finset.subsetIl" "mathcomp.boot.finset.subsetIr".
Elpi boot_pass2 "mathcomp.boot.finset.properD" "Corelib.ssr.ssrbool.andP" "mathcomp.boot.finset.disjoints_subset" "mathcomp.boot.finset.properI" "mathcomp.boot.fintype.proper_sub" "mathcomp.boot.finset.setDE".
Elpi boot_pass2 "mathcomp.boot.finset.enum_setU" "mathcomp.boot.fintype.enum_uniq" "mathcomp.boot.finset.in_set" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.seq.mem_cat" "mathcomp.boot.fintype.mem_enum" "mathcomp.boot.seq.mem_undup" "mathcomp.boot.seq.undup_uniq" "mathcomp.boot.seq.uniq_perm".
Elpi boot_pass2 "mathcomp.boot.finset.enum_setI" "Corelib.ssr.ssrbool.andbC" "mathcomp.boot.fintype.enum_uniq" "mathcomp.boot.seq.filter_uniq" "mathcomp.boot.finset.in_set" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.fintype.mem_enum" "mathcomp.boot.seq.mem_filter" "mathcomp.boot.seq.uniq_perm".
Elpi boot_pass2 "mathcomp.boot.finset.has_setU" "mathcomp.boot.finset.enum_setU" "mathcomp.boot.seq.has_cat" "mathcomp.boot.seq.has_undup" "mathcomp.boot.seq.perm_has".
Elpi boot_pass2 "mathcomp.boot.finset.all_setU" "mathcomp.boot.seq.all_cat" "mathcomp.boot.seq.all_undup" "mathcomp.boot.finset.enum_setU" "mathcomp.boot.seq.perm_all".
Elpi boot_pass2 "mathcomp.boot.finset.cardsX" "mathcomp.boot.fintype.cardX" "mathcomp.boot.finset.cardsE".
Elpi boot_pass2 "mathcomp.boot.finset.cardsXn" "mathcomp.boot.bigop.big_enum" "mathcomp.boot.bigop.big_map" "mathcomp.boot.finfun.card_family" "mathcomp.boot.finset.cardsE" "mathcomp.boot.bigop.foldrE".
Elpi boot_pass2 "mathcomp.boot.finset.imset.unlock".
Elpi boot_pass2 "mathcomp.boot.finset.imset2.unlock".
Elpi boot_pass2 "mathcomp.boot.finset.imset_f" "mathcomp.boot.finset.imsetP".
Elpi boot_pass2 "mathcomp.boot.finset.mem_imset" "Corelib.ssr.ssrbool.idP" "mathcomp.boot.finset.imsetP".
Elpi boot_pass2 "mathcomp.boot.finset.imset0" "mathcomp.boot.finset.imsetP" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.imset_eq0" "mathcomp.boot.finset.cardsD1" "mathcomp.boot.finset.cards_eq0" "mathcomp.boot.eqtype.eq_refl" "mathcomp.boot.finset.imset0" "mathcomp.boot.finset.imset_f".
Elpi boot_pass2 "mathcomp.boot.finset.imset_set1" "mathcomp.boot.finset.imsetP" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.finset.set11" "mathcomp.boot.finset.set1P" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.imset_inj" "mathcomp.boot.finset.mem_imset" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.imset_disjoint" "Corelib.ssr.ssrbool.andP" "mathcomp.boot.finset.imsetP" "mathcomp.boot.finset.mem_imset" "mathcomp.boot.fintype.pred0Pn".
Elpi boot_pass2 "mathcomp.boot.finset.imset2_f" "mathcomp.boot.finset.imset2P".
Elpi boot_pass2 "mathcomp.boot.finset.mem_imset2" "Corelib.ssr.ssrbool.andP" "mathcomp.boot.finset.imset2P".
Elpi boot_pass2 "mathcomp.boot.finset.sub_imset_pre" "mathcomp.boot.finset.imsetP" "mathcomp.boot.finset.imset_f" "mathcomp.boot.finset.in_set" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.fintype.subsetP".
Elpi boot_pass2 "mathcomp.boot.finset.preimsetS" "mathcomp.boot.finset.in_set" "mathcomp.boot.fintype.subsetP".
Elpi boot_pass2 "mathcomp.boot.finset.preimset0" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.preimsetT" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.preimsetI" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.preimsetU" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.preimsetD" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.preimsetC" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.imsetS" "mathcomp.boot.finset.imsetP" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.fintype.subsetP".
Elpi boot_pass2 "mathcomp.boot.finset.imset_proper" "Corelib.ssr.ssrbool.contra" "mathcomp.boot.finset.imsetP" "mathcomp.boot.finset.imsetS" "mathcomp.boot.finset.imset_f" "Corelib.ssr.ssrbool.inPhantom" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.fintype.properE" "mathcomp.boot.fintype.properP" "mathcomp.boot.fintype.subsetP".
Elpi boot_pass2 "mathcomp.boot.finset.preimset_proper" "mathcomp.boot.fintype.f_iinv" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.preimsetS" "mathcomp.boot.fintype.properE" "mathcomp.boot.fintype.properP" "mathcomp.boot.fintype.subsetP" "mathcomp.boot.fintype.subsetPn".
Elpi boot_pass2 "mathcomp.boot.finset.imsetU" "Corelib.ssr.ssrbool.andbT" "mathcomp.boot.finset.eqEsubset" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.finset.imsetP" "mathcomp.boot.finset.imsetS" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.finset.setUP" "mathcomp.boot.finset.subUset" "mathcomp.boot.fintype.subsetP" "mathcomp.boot.finset.subsetUl" "mathcomp.boot.finset.subsetUr".
Elpi boot_pass2 "mathcomp.boot.finset.imsetI" "Corelib.ssr.ssrbool.andTb" "mathcomp.boot.finset.eqEsubset" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.finset.imsetP" "mathcomp.boot.finset.imsetS" "mathcomp.boot.finset.imset_f" "Corelib.ssr.ssrbool.inPhantom" "mathcomp.boot.finset.in_set" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.finset.setIP" "mathcomp.boot.finset.subsetI" "mathcomp.boot.finset.subsetIl" "mathcomp.boot.finset.subsetIr" "mathcomp.boot.fintype.subsetP".
Elpi boot_pass2 "mathcomp.boot.finset.imset2Sl" "mathcomp.boot.finset.imset2P" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.fintype.subsetP".
Elpi boot_pass2 "mathcomp.boot.finset.imset2Sr" "mathcomp.boot.finset.imset2P" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.fintype.subsetP".
Elpi boot_pass2 "mathcomp.boot.finset.eq_preimset" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.eq_imset" "mathcomp.boot.finset.imsetP" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.eq_in_imset" "mathcomp.boot.finset.imsetP" "Corelib.ssr.ssrbool.inPhantom" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.eq_in_imset2" "mathcomp.boot.finset.imset2P" "Corelib.ssr.ssrbool.inPhantom" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.imset2_pair" "Corelib.ssr.ssrbool.andP" "mathcomp.boot.finset.imset2P" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.setXS" "mathcomp.boot.finset.imset2S" "mathcomp.boot.finset.imset2_pair" "Corelib.ssr.ssrbool.is_true_true".
Elpi boot_pass2 "mathcomp.boot.finset.pick_set1" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.eqtype.eq_refl" "mathcomp.boot.finset.in_set1".
Elpi boot_pass2 "mathcomp.boot.finset.set1K" "mathcomp.boot.finset.cards1" "mathcomp.boot.eqtype.eq_refl" "mathcomp.boot.finset.pick_set1".
Elpi boot_pass2 "mathcomp.boot.finset.omap_unset1K" "mathcomp.boot.finset.cards1P" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.finset.set1K".
Elpi boot_pass2 "mathcomp.boot.finset.unset10" "mathcomp.boot.finset.cards0".
Elpi boot_pass2 "mathcomp.boot.finset.unset1K" "mathcomp.boot.finset.cards1P" "mathcomp.boot.finset.pick_set1".
Elpi boot_pass2 "mathcomp.boot.finset.setXnS" "mathcomp.boot.finset.setXnP" "mathcomp.boot.fintype.subsetP".
Elpi boot_pass2 "mathcomp.boot.finset.eq_setXn" "mathcomp.boot.finset.eqEsubset" "mathcomp.boot.eqtype.eqP" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.finset.setXnS" "mathcomp.boot.fintype.subxx_hint".
Elpi boot_pass2 "mathcomp.boot.finset.big_set1E" "mathcomp.boot.bigop.big_pred1_eq_id" "mathcomp.boot.bigop.eq_bigl" "mathcomp.boot.finset.in_set1".
Elpi boot_pass2 "mathcomp.boot.finset.subset_le_big_cond" "mathcomp.boot.finset.in_set" "mathcomp.boot.bigop.sub_le_big" "mathcomp.boot.fintype.subsetP".
Elpi boot_pass2 "mathcomp.boot.finset.big_imset_idem" "mathcomp.boot.bigop.big_image" "mathcomp.boot.bigop.big_undup" "mathcomp.boot.fintype.imageP" "mathcomp.boot.finset.imsetP" "mathcomp.boot.bigop.perm_big" "mathcomp.boot.seq.perm_undup".
Elpi boot_pass2 "mathcomp.boot.finset.big_set1" "mathcomp.boot.bigop.big_pred1" "mathcomp.boot.finset.in_set1" "Corelib.ssr.ssrbool.simpl_predE".
Elpi boot_pass2 "mathcomp.boot.finset.big_setID" "mathcomp.boot.bigop.bigID" "mathcomp.boot.bigop.eq_bigl" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setDE".
Elpi boot_pass2 "mathcomp.boot.finset.big_setIDcond" "mathcomp.boot.bigop.big_mkcondr" "mathcomp.boot.finset.big_setID".
Elpi boot_pass2 "mathcomp.boot.finset.big_setD1" "Corelib.ssr.ssrbool.andbC" "mathcomp.boot.bigop.bigD1" "mathcomp.boot.bigop.eq_bigl" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.in_set1".
Elpi boot_pass2 "mathcomp.boot.finset.big_setU1" "mathcomp.boot.finset.big_setD1" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.finset.setU11" "mathcomp.boot.finset.setU1K".
Elpi boot_pass2 "mathcomp.boot.finset.big_subset_idem_cond" "mathcomp.boot.finset.big_setIDcond" "mathcomp.boot.bigop.Monoid.mulmA" "mathcomp.boot.finset.setIidPr".
Elpi boot_pass2 "mathcomp.boot.finset.big_subset_idem" "mathcomp.boot.bigop.big_condT" "mathcomp.boot.finset.big_subset_idem_cond".
Elpi boot_pass2 "mathcomp.boot.finset.big_setU_cond" "mathcomp.boot.finset.big_setIDcond" "mathcomp.boot.finset.big_subset_idem_cond" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.bigop.Monoid.mulmA" "mathcomp.boot.bigop.Monoid.mulmCA" "mathcomp.boot.finset.set0U" "mathcomp.boot.finset.setDUl" "mathcomp.boot.finset.setDv" "mathcomp.boot.finset.setUK" "mathcomp.boot.finset.subsetIr".
Elpi boot_pass2 "mathcomp.boot.finset.big_setU" "mathcomp.boot.bigop.big_condT" "mathcomp.boot.finset.big_setU_cond".
Elpi boot_pass2 "mathcomp.boot.finset.big_imset" "Corelib.ssr.ssrbool.andP" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.bigop.eq_bigl" "mathcomp.boot.fintype.f_iinv" "Corelib.ssr.ssrbool.idP" "mathcomp.boot.fintype.imageP" "mathcomp.boot.finset.imsetP" "Corelib.ssr.ssrbool.inPhantom" "mathcomp.boot.eqtype.insubT" "mathcomp.boot.fintype.mem_iinv" "mathcomp.boot.bigop.reindex_omap" "Corelib.ssr.ssrfun.svalP".
Elpi boot_pass2 "mathcomp.boot.finset.big_imset_cond" "mathcomp.boot.finset.big_imset" "mathcomp.boot.bigop.big_mkcondr" "Corelib.ssr.ssrbool.inPhantom".
Elpi boot_pass2 "mathcomp.boot.finset.partition_big_imset" "mathcomp.boot.finset.imsetP" "mathcomp.boot.bigop.partition_big".
Elpi boot_pass2 "mathcomp.boot.finset.big_cards1" "mathcomp.boot.finset.cards1" "mathcomp.boot.finset.cards1P" "mathcomp.boot.bigop.eq_bigl" "mathcomp.boot.eqtype.eq_refl" "mathcomp.boot.bigop.reindex_omap" "mathcomp.boot.finset.set1K".
Elpi boot_pass2 "mathcomp.boot.finset.bigA_distr" "Corelib.ssr.ssrunder.Under_rel.Under_rel_from_rel" "mathcomp.boot.bigop.bigA_distr_bigA" "mathcomp.boot.bigop.big_bool" "mathcomp.boot.finset.big_imset" "mathcomp.boot.bigop.congr_big" "mathcomp.boot.eqtype.eqP" "Corelib.ssr.ssrclasses.eq_Reflexive" "mathcomp.boot.bigop.eq_bigr" "Corelib.ssr.ssrfun.esym" "mathcomp.boot.finset.imsetP" "Corelib.ssr.ssrbool.inPhantom" "mathcomp.boot.finset.in_setT" "mathcomp.boot.finset.subTset" "mathcomp.boot.fintype.subsetP" "Corelib.ssr.ssrunder.Under_rel.under_rel_done".
Elpi boot_pass2 "mathcomp.boot.finset.imset2_set1l" "mathcomp.boot.finset.imset2P" "mathcomp.boot.finset.imsetP" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.finset.set11" "mathcomp.boot.finset.set1P" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.imset2_set1r" "mathcomp.boot.finset.imset2P" "mathcomp.boot.finset.imsetP" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.finset.set11" "mathcomp.boot.finset.set1P" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.imset_card" "mathcomp.boot.finset.cardsE".
Elpi boot_pass2 "mathcomp.boot.finset.leq_imset_card" "mathcomp.boot.finset.imset_card" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.fintype.leq_image_card".
Elpi boot_pass2 "mathcomp.boot.finset.card_in_imset" "mathcomp.boot.fintype.card_in_image" "mathcomp.boot.finset.imset_card" "Corelib.ssr.ssrbool.inPhantom".
Elpi boot_pass2 "mathcomp.boot.finset.card_imset" "mathcomp.boot.fintype.card_image" "mathcomp.boot.finset.imset_card".
Elpi boot_pass2 "mathcomp.boot.finset.can2_in_imset_pre" "Corelib.ssr.ssrbool.idP" "mathcomp.boot.finset.imsetP" "Corelib.ssr.ssrbool.inPhantom" "mathcomp.boot.finset.in_set" "Corelib.ssr.ssrbool.onPhantom" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.can2_imset_pre" "mathcomp.boot.finset.can2_in_imset_pre" "Corelib.ssr.ssrbool.in1W".
Elpi boot_pass2 "mathcomp.boot.finset.on_card_preimset" "mathcomp.boot.finset.can2_in_imset_pre" "Corelib.ssr.ssrbool.can_in_inj" "mathcomp.boot.finset.card_in_imset" "Corelib.ssr.ssrbool.inPhantom" "Corelib.ssr.ssrbool.onPhantom".
Elpi boot_pass2 "mathcomp.boot.finset.can_imset_pre" "mathcomp.boot.finset.can2_imset_pre" "Corelib.ssr.ssrfun.can_inj" "mathcomp.boot.fintype.card_codom" "mathcomp.boot.fintype.f_iinv" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.fintype.subsetP" "mathcomp.boot.fintype.subset_cardP".
Elpi boot_pass2 "mathcomp.boot.finset.imset_id" "mathcomp.boot.finset.can_imset_pre" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.card_preimset" "mathcomp.boot.fintype.card_codom" "mathcomp.boot.fintype.f_iinv" "mathcomp.boot.fintype.iinv_f" "Corelib.ssr.ssrbool.is_true_true" "Corelib.ssr.ssrbool.onW_bij" "mathcomp.boot.finset.on_card_preimset" "mathcomp.boot.fintype.subsetP" "mathcomp.boot.fintype.subset_cardP".
Elpi boot_pass2 "mathcomp.boot.finset.card_powerset" "Corelib.ssr.ssrbool.addbF" "mathcomp.boot.fintype.card_bool" "mathcomp.boot.finset.card_imset" "mathcomp.boot.finfun.card_pffun_on" "mathcomp.boot.fintype.eq_card" "mathcomp.boot.fintype.eq_subset" "mathcomp.boot.finfun.ffunE" "mathcomp.boot.finfun.ffunP" "mathcomp.boot.finset.imsetP" "mathcomp.boot.finset.in_set" "mathcomp.boot.eqtype.negb_eqb" "mathcomp.boot.finfun.pffun_onP" "mathcomp.boot.eqtype.val_inj".
Elpi boot_pass2 "mathcomp.boot.finset.imset_comp" "Corelib.ssr.ssrbool.andP" "mathcomp.boot.finset.imsetP" "mathcomp.boot.finset.imset_f" "mathcomp.boot.finset.setP" "mathcomp.boot.fintype.subsetP" "mathcomp.boot.fintype.subset_eqP".
Elpi boot_pass2 "mathcomp.boot.finset.bigcup_sup" "mathcomp.boot.bigop.bigD1" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.finset.subsetUl".
Elpi boot_pass2 "mathcomp.boot.finset.bigcup_max" "mathcomp.boot.finset.bigcup_sup" "mathcomp.boot.fintype.subset_trans".
Elpi boot_pass2 "mathcomp.boot.finset.bigcup_disjoint" "mathcomp.boot.finset.bigcup_disjointP".
Elpi boot_pass2 "mathcomp.boot.finset.bigcup_setU" "mathcomp.boot.finset.bigcupP" "mathcomp.boot.finset.in_set" "Corelib.ssr.ssrbool.is_true_true" "Corelib.ssr.ssrbool.orbT" "mathcomp.boot.finset.setP" "mathcomp.boot.finset.setUP".
Elpi boot_pass2 "mathcomp.boot.finset.bigcap_inf" "mathcomp.boot.bigop.bigD1" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.finset.subsetIl".
Elpi boot_pass2 "mathcomp.boot.finset.bigcap_min" "mathcomp.boot.finset.bigcap_inf" "mathcomp.boot.fintype.subset_trans".
Elpi boot_pass2 "mathcomp.boot.finset.setC_bigcup" "mathcomp.boot.bigop.big_morph" "mathcomp.boot.finset.setC0" "mathcomp.boot.finset.setCU".
Elpi boot_pass2 "mathcomp.boot.finset.setC_bigcap" "mathcomp.boot.bigop.big_morph" "mathcomp.boot.finset.setCI" "mathcomp.boot.finset.setCT".
Elpi boot_pass2 "mathcomp.boot.finset.bigcap_setU" "mathcomp.boot.finset.bigcup_setU" "mathcomp.boot.finset.setCI" "mathcomp.boot.finset.setC_bigcap" "mathcomp.boot.finset.setC_inj".
Elpi boot_pass2 "mathcomp.boot.finset.bigcap_seq" "mathcomp.boot.finset.bigcup_seq" "mathcomp.boot.finset.setC_bigcap" "mathcomp.boot.finset.setC_inj".
Elpi boot_pass2 "mathcomp.boot.finset.curry_imset2X" "mathcomp.boot.fintype.eq_image" "mathcomp.boot.finset.in_set" "Corelib.ssr.ssrbool.in_simpl" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.curry_imset2l" "mathcomp.boot.finset.bigcupP" "mathcomp.boot.finset.imset2P" "mathcomp.boot.finset.imsetP" "mathcomp.boot.finset.imset_f" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.curry_imset2r" "mathcomp.boot.finset.bigcupP" "mathcomp.boot.finset.imset2P" "mathcomp.boot.finset.imsetP" "mathcomp.boot.finset.imset_f" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.imset2Ul" "mathcomp.boot.finset.bigcup_setU" "mathcomp.boot.finset.curry_imset2l".
Elpi boot_pass2 "mathcomp.boot.finset.imset2Ur" "mathcomp.boot.finset.bigcup_setU" "mathcomp.boot.finset.curry_imset2r".
Elpi boot_pass2 "mathcomp.boot.finset.leq_card_setU" "mathcomp.boot.ssrnat.addn0" "mathcomp.boot.finset.cardsUI" "mathcomp.boot.finset.cards_eq0" "mathcomp.boot.eqtype.eq_sym" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.ssrnat.leq_add2l" "mathcomp.boot.ssrnat.mono_leqif" "mathcomp.boot.finset.setI_eq0".
Elpi boot_pass2 "mathcomp.boot.finset.leq_card_cover" "mathcomp.boot.finset.cards0" "mathcomp.boot.eqtype.eq_sym" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.ssrnat.leq_add2l" "mathcomp.boot.finset.leq_card_setU" "mathcomp.boot.ssrnat.leq_trans" "mathcomp.boot.ssrnat.leqnn".
Elpi boot_pass2 "mathcomp.boot.finset.imset_cover" "mathcomp.boot.finset.bigcupP" "mathcomp.boot.finset.imsetP" "mathcomp.boot.finset.imset_f" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.cover1" "mathcomp.boot.finset.big_set1".
Elpi boot_pass2 "mathcomp.boot.finset.trivIset1" "mathcomp.boot.finset.big_set1" "mathcomp.boot.finset.cover1" "mathcomp.boot.eqtype.eq_refl".
Elpi boot_pass2 "mathcomp.boot.finset.trivIsetD" "Corelib.ssr.ssrbool.inPhantom" "mathcomp.boot.finset.setDP" "mathcomp.boot.finset.trivIsetP".
Elpi boot_pass2 "mathcomp.boot.finset.trivIsetU" "mathcomp.boot.finset.bigcup_sup" "mathcomp.boot.fintype.disjointW" "mathcomp.boot.fintype.disjoint_sym" "Corelib.ssr.ssrbool.inPhantom" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.finset.setUP" "mathcomp.boot.finset.trivIsetP".
Elpi boot_pass2 "mathcomp.boot.finset.coverD1" "Corelib.ssr.ssrbool.andP" "Corelib.ssr.ssrbool.andbT" "mathcomp.boot.finset.bigcupP" "mathcomp.boot.eqtype.contraNneq" "mathcomp.boot.fintype.disjointFr" "Corelib.ssr.ssrbool.idP" "Corelib.ssr.ssrbool.inPhantom" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.in_set1" "mathcomp.boot.finset.setD1P" "mathcomp.boot.finset.setP" "mathcomp.boot.finset.trivIsetP".
Elpi boot_pass2 "mathcomp.boot.finset.trivIsetI" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.finset.setI_powerset" "mathcomp.boot.finset.subsetIl" "mathcomp.boot.finset.trivIsetS".
Elpi boot_pass2 "mathcomp.boot.finset.cover_setI" "Corelib.ssr.ssrbool.andbT" "mathcomp.boot.finset.bigcup_max" "mathcomp.boot.finset.bigcupsP" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.finset.setIdP" "mathcomp.boot.finset.subsetI" "mathcomp.boot.fintype.subxx_hint".
Elpi boot_pass2 "mathcomp.boot.finset.mem_pblock" "Corelib.ssr.ssrbool.andP" "mathcomp.boot.finset.bigcupP" "Corelib.ssr.ssrfun.esym" "mathcomp.boot.finset.in_set".
Elpi boot_pass2 "mathcomp.boot.finset.pblock_mem" "Corelib.ssr.ssrbool.andP" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.mem_pblock".
Elpi boot_pass2 "mathcomp.boot.finset.def_pblock" "mathcomp.boot.finset.bigcupP" "mathcomp.boot.eqtype.contraNeq" "Corelib.ssr.ssrbool.inPhantom" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.finset.mem_pblock" "mathcomp.boot.finset.pblock_mem" "mathcomp.boot.fintype.pred0Pn" "mathcomp.boot.finset.trivIsetP".
Elpi boot_pass2 "mathcomp.boot.finset.same_pblock" "Corelib.ssr.ssrbool.andP" "mathcomp.boot.finset.def_pblock" "mathcomp.boot.finset.in_set".
Elpi boot_pass2 "mathcomp.boot.finset.eq_pblock" "Corelib.ssr.ssrbool.andP" "mathcomp.boot.eqtype.eqP" "Corelib.ssr.ssrbool.idP" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.mem_pblock" "mathcomp.boot.finset.same_pblock".
Elpi boot_pass2 "mathcomp.boot.finset.trivIsetU1" "Corelib.ssr.ssrbool.contra" "mathcomp.boot.fintype.disjoint_sym" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.eqtype.eq_refl" "Corelib.ssr.ssrbool.inPhantom" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.finset.setI_eq0" "mathcomp.boot.finset.setIid" "mathcomp.boot.finset.setU1P" "mathcomp.boot.finset.trivIsetP".
Elpi boot_pass2 "mathcomp.boot.finset.cover_imset" "mathcomp.boot.finset.bigcupP" "mathcomp.boot.finset.imsetP" "mathcomp.boot.finset.imset_f" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.trivIimset" "mathcomp.boot.eqtype.contraNeq" "mathcomp.boot.eqtype.contraNneq" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.eqtype.eq_refl" "mathcomp.boot.eqtype.eq_sym" "mathcomp.boot.finset.imsetP" "Corelib.ssr.ssrbool.inPhantom" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.finset.setI_eq0" "mathcomp.boot.finset.setIid" "mathcomp.boot.finset.trivIsetP".
Elpi boot_pass2 "mathcomp.boot.finset.cover_partition" "Corelib.ssr.ssrbool.and3P" "mathcomp.boot.eqtype.eqP".
Elpi boot_pass2 "mathcomp.boot.finset.partition0" "Corelib.ssr.ssrbool.and3P" "Corelib.ssr.ssrbool.contraNF".
Elpi boot_pass2 "mathcomp.boot.finset.partition_neq0" "mathcomp.boot.eqtype.contraTneq" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.finset.partition0".
Elpi boot_pass2 "mathcomp.boot.finset.partition_trivIset" "Corelib.ssr.ssrbool.and3P".
Elpi boot_pass2 "mathcomp.boot.finset.partitionS" "mathcomp.boot.finset.bigcup_max" "mathcomp.boot.finset.cover_partition" "mathcomp.boot.fintype.subxx_hint".
Elpi boot_pass2 "mathcomp.boot.finset.partitionD1" "Corelib.ssr.ssrbool.and3P" "Corelib.ssr.ssrbool.andbF" "mathcomp.boot.finset.coverD1" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.eqtype.eq_refl" "mathcomp.boot.finset.in_set" "Corelib.ssr.ssrbool.is_true_true" "Corelib.ssr.ssrbool.negbTE" "mathcomp.boot.finset.trivIsetD".
Elpi boot_pass2 "mathcomp.boot.finset.partitionU1" "Corelib.ssr.ssrbool.and3P" "Corelib.ssr.ssrbool.andbT" "mathcomp.boot.finset.big_set1" "mathcomp.boot.finset.bigcup_disjointP" "mathcomp.boot.finset.bigcup_setU" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.eqtype.eq_refl" "mathcomp.boot.eqtype.eq_sym" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.in_set1" "Corelib.ssr.ssrbool.negbTE" "Corelib.ssr.ssrbool.orbF" "mathcomp.boot.finset.trivIsetU1".
Elpi boot_pass2 "mathcomp.boot.finset.partition_set0" "Corelib.ssr.ssrbool.and3P" "mathcomp.boot.finset.big_set0" "mathcomp.boot.finset.bigcup0P" "mathcomp.boot.finset.cards0" "mathcomp.boot.eqtype.contraNeq" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.eqtype.eq_refl" "mathcomp.boot.finset.in_set" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.finset.set0Pn".
Elpi boot_pass2 "mathcomp.boot.finset.card_partition" "Corelib.ssr.ssrbool.and3P" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.ssrnat.eqnP".
Elpi boot_pass2 "mathcomp.boot.finset.card_uniform_partition" "mathcomp.boot.finset.card_partition" "mathcomp.boot.bigop.eq_bigr" "Corelib.ssr.ssrbool.inPhantom" "mathcomp.boot.bigop.sum_nat_const".
Elpi boot_pass2 "mathcomp.boot.finset.partition_pigeonhole" "mathcomp.boot.ssrnat.add1n" "Corelib.ssr.ssrbool.andbT" "mathcomp.boot.finset.card_in_imset" "mathcomp.boot.fintype.card_le1_eqP" "mathcomp.boot.finset.cardsU1" "Corelib.ssr.ssrbool.contraTT" "mathcomp.boot.eqtype.contraTneq" "mathcomp.boot.finset.cover_partition" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.finset.eq_pblock" "mathcomp.boot.eqtype.eq_refl" "mathcomp.boot.fintype.forall_inP" "mathcomp.boot.fintype.forall_inPn" "mathcomp.boot.finset.imsetP" "Corelib.ssr.ssrbool.inPhantom" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.in_set1" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.ssrnat.ltnNge" "mathcomp.boot.ssrnat.ltnS" "mathcomp.boot.finset.mem_pblock" "Corelib.ssr.ssrbool.negbK" "mathcomp.boot.finset.partition_trivIset" "mathcomp.boot.finset.pblock_mem" "mathcomp.boot.finset.set0Pn" "mathcomp.boot.finset.setD1K" "mathcomp.boot.fintype.subsetP" "mathcomp.boot.fintype.subset_leq_card".
Elpi boot_pass2 "mathcomp.boot.finset.big_trivIset_cond" "Corelib.ssr.ssrbool.andP" "Corelib.ssr.ssrbool.andbAC" "mathcomp.boot.finset.def_pblock" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.bigop.eq_bigl" "mathcomp.boot.bigop.eq_bigr" "mathcomp.boot.eqtype.eq_refl" "Corelib.ssr.ssrbool.idP" "mathcomp.boot.finset.mem_pblock" "mathcomp.boot.bigop.partition_big" "mathcomp.boot.finset.pblock_mem".
Elpi boot_pass2 "mathcomp.boot.finset.big_trivIset" "Corelib.ssr.ssrbool.andbT" "mathcomp.boot.finset.big_trivIset_cond" "mathcomp.boot.bigop.eq_bigl" "mathcomp.boot.bigop.eq_bigr".
Elpi boot_pass2 "mathcomp.boot.finset.set_partition_big_cond" "Corelib.ssr.ssrbool.and3P" "mathcomp.boot.finset.big_trivIset_cond" "mathcomp.boot.eqtype.eqP".
Elpi boot_pass2 "mathcomp.boot.finset.set_partition_big" "Corelib.ssr.ssrbool.and3P" "mathcomp.boot.finset.big_trivIset" "mathcomp.boot.eqtype.eqP".
Elpi boot_pass2 "mathcomp.boot.finset.partition_disjoint_bigcup" "mathcomp.boot.finset.big_imset" "mathcomp.boot.bigop.big_mkcond" "mathcomp.boot.finset.big_set0" "mathcomp.boot.finset.big_trivIset" "mathcomp.boot.eqtype.contraNeq" "mathcomp.boot.eqtype.contraNneq" "mathcomp.boot.finset.cover_imset" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.bigop.eq_bigr" "mathcomp.boot.eqtype.eq_refl" "Corelib.ssr.ssrfun.esym" "mathcomp.boot.finset.imsetP" "Corelib.ssr.ssrbool.inPhantom" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setI_eq0" "mathcomp.boot.finset.setIdP" "mathcomp.boot.finset.setIid" "mathcomp.boot.finset.trivIsetP".
Elpi boot_pass2 "mathcomp.boot.finset.Pxx_subproof" "Corelib.ssr.ssrbool.inPhantom" "mathcomp.boot.finset.in_set" "Corelib.ssr.ssrbool.is_true_true".
Elpi boot_pass2 "mathcomp.boot.finset.equivalence_partitionP" "mathcomp.boot.finset.Pxx_subproof" "Corelib.ssr.ssrbool.andP" "Corelib.ssr.ssrbool.andb_id2l" "mathcomp.boot.finset.bigcupP" "mathcomp.boot.finset.bigcupsP" "Corelib.ssr.ssrbool.contraR" "mathcomp.boot.finset.eqEsubset" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.finset.imsetP" "mathcomp.boot.finset.imset_f" "Corelib.ssr.ssrbool.inPhantom" "mathcomp.boot.finset.in_set" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.fintype.pred0Pn" "mathcomp.boot.finset.setIdE" "mathcomp.boot.finset.setP" "Corelib.ssr.ssrbool.simpl_predE" "mathcomp.boot.finset.subsetIl" "mathcomp.boot.fintype.subsetP" "mathcomp.boot.finset.trivIsetP".
Elpi boot_pass2 "mathcomp.boot.finset.pblock_equivalence_partition" "mathcomp.boot.finset.Pxx_subproof" "Corelib.ssr.ssrbool.and3P" "mathcomp.boot.finset.def_pblock" "mathcomp.boot.finset.equivalence_partitionP" "mathcomp.boot.finset.imset_f" "Corelib.ssr.ssrbool.inPhantom" "mathcomp.boot.finset.in_set".
Elpi boot_pass2 "mathcomp.boot.finset.pblock_equivalence" "Corelib.ssr.ssrbool.and3P" "mathcomp.boot.eqtype.eqP" "Corelib.ssr.ssrbool.inPhantom" "mathcomp.boot.finset.mem_pblock" "mathcomp.boot.finset.same_pblock".
Elpi boot_pass2 "mathcomp.boot.finset.equivalence_partition_pblock" "Corelib.ssr.ssrbool.and3P" "mathcomp.boot.finset.bigcupP" "mathcomp.boot.finset.bigcup_max" "mathcomp.boot.finset.def_pblock" "mathcomp.boot.eqtype.eqP" "Corelib.ssr.ssrbool.idP" "mathcomp.boot.finset.imsetP" "Corelib.ssr.ssrbool.inPhantom" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.eqtype.memPn" "mathcomp.boot.finset.pblock_mem" "mathcomp.boot.finset.set0Pn" "mathcomp.boot.finset.setIidPr" "mathcomp.boot.finset.setP" "mathcomp.boot.fintype.subxx_hint".
Elpi boot_pass2 "mathcomp.boot.finset.preim_partitionP" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.eqtype.eq_refl" "mathcomp.boot.finset.equivalence_partitionP" "Corelib.ssr.ssrbool.inPhantom".
Elpi boot_pass2 "mathcomp.boot.finset.preim_partition_pblock" "Corelib.ssr.ssrbool.and3P" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.finset.eq_in_imset" "mathcomp.boot.finset.eq_pblock" "mathcomp.boot.finset.equivalence_partition_pblock" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.setP".
Elpi boot_pass2 "mathcomp.boot.finset.transversalP" "Corelib.ssr.ssrbool.and3P" "Corelib.ssr.ssrbool.andP" "Corelib.ssr.ssrbool.andbA" "mathcomp.boot.finset.bigcupP" "mathcomp.boot.finset.cards1P" "mathcomp.boot.finset.def_pblock" "mathcomp.boot.finset.eqEsubset" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.eqtype.eq_refl" "Corelib.ssr.ssrfun.esym" "mathcomp.boot.fintype.forall_inP" "Corelib.ssr.ssrbool.idP" "mathcomp.boot.finset.imsetP" "mathcomp.boot.finset.imset_f" "Corelib.ssr.ssrbool.inPhantom" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.in_set1" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.eqtype.memPn" "mathcomp.boot.finset.mem_pblock" "mathcomp.boot.finset.pblock_mem" "mathcomp.boot.finset.same_pblock" "mathcomp.boot.finset.set0Pn" "mathcomp.boot.finset.setIP" "mathcomp.boot.finset.sub1set" "mathcomp.boot.fintype.subsetP".
Elpi boot_pass2 "mathcomp.boot.finset.transversal_sub" "Corelib.ssr.ssrbool.and3P".
Elpi boot_pass2 "mathcomp.boot.finset.tiP_subproof" "Corelib.ssr.ssrbool.and3P" "Corelib.ssr.ssrbool.andP".
Elpi boot_pass2 "mathcomp.boot.finset.sXP_subproof" "Corelib.ssr.ssrbool.and3P" "Corelib.ssr.ssrbool.andP" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.fintype.subsetP".
Elpi boot_pass2 "mathcomp.boot.finset.trX_subproof" "Corelib.ssr.ssrbool.and3P" "mathcomp.boot.fintype.forall_inP" "Corelib.ssr.ssrbool.inPhantom".
Elpi boot_pass2 "mathcomp.boot.finset.setI_transversal_pblock" "mathcomp.boot.finset.cards1P" "mathcomp.boot.finset.enum_set1" "Corelib.ssr.ssrbool.inPhantom" "mathcomp.boot.finset.trX_subproof".
Elpi boot_pass2 "mathcomp.boot.finset.repr_mem_pblock" "Corelib.ssr.ssrbool.inPhantom" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.finset.setI_transversal_pblock" "mathcomp.boot.finset.sub1set" "mathcomp.boot.finset.subsetIr" "mathcomp.boot.finset.trX_subproof".
Elpi boot_pass2 "mathcomp.boot.finset.repr_mem_transversal" "Corelib.ssr.ssrbool.inPhantom" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.finset.setI_transversal_pblock" "mathcomp.boot.finset.sub1set" "mathcomp.boot.finset.subsetIl" "mathcomp.boot.finset.trX_subproof".
Elpi boot_pass2 "mathcomp.boot.finset.pblockK" "mathcomp.boot.finset.bigcupP" "mathcomp.boot.finset.def_pblock" "Corelib.ssr.ssrfun.esym" "Corelib.ssr.ssrbool.inPhantom" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.sXP_subproof" "mathcomp.boot.finset.set1P" "mathcomp.boot.finset.setI_transversal_pblock" "mathcomp.boot.finset.tiP_subproof" "mathcomp.boot.finset.trX_subproof".
Elpi boot_pass2 "mathcomp.boot.finset.pblock_transversal" "mathcomp.boot.finset.cards1P" "Corelib.ssr.ssrbool.idP" "mathcomp.boot.finset.imsetP" "Corelib.ssr.ssrbool.inPhantom" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.finset.pblock_mem" "mathcomp.boot.finset.repr_mem_transversal" "mathcomp.boot.finset.sXP_subproof" "mathcomp.boot.finset.setP" "mathcomp.boot.finset.tiP_subproof" "mathcomp.boot.finset.trX_subproof" "mathcomp.boot.finset.transversal_reprK".
Elpi boot_pass2 "mathcomp.boot.finset.card_transversal" "mathcomp.boot.finset.card_in_imset" "Corelib.ssr.ssrbool.inPhantom" "mathcomp.boot.finset.pblock_inj" "mathcomp.boot.finset.pblock_transversal" "mathcomp.boot.finset.sXP_subproof" "mathcomp.boot.finset.tiP_subproof" "mathcomp.boot.finset.trX_subproof".
Elpi boot_pass2 "mathcomp.boot.finset.im_transversal_repr" "mathcomp.boot.finset.eq_in_imset" "mathcomp.boot.finset.imset_comp" "mathcomp.boot.finset.imset_id" "Corelib.ssr.ssrbool.inPhantom" "mathcomp.boot.finset.pblockK" "mathcomp.boot.finset.pblock_transversal" "mathcomp.boot.finset.sXP_subproof" "mathcomp.boot.finset.tiP_subproof" "mathcomp.boot.finset.trX_subproof".
Elpi boot_pass2 "mathcomp.boot.finset.partition_partition" "Corelib.ssr.ssrbool.and3P" "Corelib.ssr.ssrbool.andP" "Corelib.ssr.ssrbool.andbC" "mathcomp.boot.finset.big_trivIset" "mathcomp.boot.finset.bigcupP" "mathcomp.boot.finset.bigcup_max" "Corelib.ssr.ssrbool.contra" "Corelib.ssr.ssrbool.contraR" "mathcomp.boot.finset.cover_imset" "mathcomp.boot.finset.def_pblock" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.eqtype.eq_refl" "mathcomp.boot.finset.imsetP" "Corelib.ssr.ssrbool.inPhantom" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.eqtype.memPn" "mathcomp.boot.fintype.pred0Pn" "mathcomp.boot.finset.set0Pn" "mathcomp.boot.finset.subset0" "mathcomp.boot.fintype.subsetP" "mathcomp.boot.fintype.subxx_hint" "mathcomp.boot.finset.trivIimset".
Elpi boot_pass2 "mathcomp.boot.finset.indexed_partition" "Corelib.ssr.ssrbool.andbT" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.eqtype.eq_refl" "mathcomp.boot.eqtype.eq_sym" "mathcomp.boot.finset.imsetP" "Corelib.ssr.ssrbool.inPhantom" "Corelib.ssr.ssrbool.is_true_true" "Corelib.ssr.ssrbool.negP" "mathcomp.boot.finset.trivIimset".
Elpi boot_pass2 "mathcomp.boot.finset.imset_trivIset" "mathcomp.boot.finset.imsetP" "mathcomp.boot.finset.imset_disjoint" "mathcomp.boot.finset.imset_f" "mathcomp.boot.finset.imset_inj" "Corelib.ssr.ssrbool.inPhantom" "mathcomp.boot.eqtype.inj_eq" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.finset.trivIsetP".
Elpi boot_pass2 "mathcomp.boot.finset.imset0mem" "mathcomp.boot.eqtype.eqP" "Corelib.ssr.ssrfun.esym" "Corelib.ssr.ssrbool.idP" "mathcomp.boot.finset.imset0" "mathcomp.boot.finset.imsetP" "mathcomp.boot.finset.imset_eq0".
Elpi boot_pass2 "mathcomp.boot.finset.imset_partition" "mathcomp.boot.finset.cover_imset" "mathcomp.boot.finset.imset0mem" "mathcomp.boot.finset.imset_cover" "mathcomp.boot.finset.imset_inj" "mathcomp.boot.finset.imset_trivIset" "mathcomp.boot.eqtype.inj_eq".
Elpi boot_pass2 "mathcomp.boot.finset.minset_eq" "mathcomp.boot.fintype.eq_forallb".
Elpi boot_pass2 "mathcomp.boot.finset.minsetinf" "mathcomp.boot.finset.minsetP".
Elpi boot_pass2 "mathcomp.boot.finset.maxset_eq" "mathcomp.boot.finset.minset_eq".
Elpi boot_pass2 "mathcomp.boot.finset.maxminset".
Elpi boot_pass2 "mathcomp.boot.finset.minmaxset" "mathcomp.boot.finset.minset_eq" "mathcomp.boot.finset.setCK".
Elpi boot_pass2 "mathcomp.boot.finset.maxsetsup" "mathcomp.boot.finset.maxsetP".
Elpi boot_pass2 "mathcomp.boot.finset.subset_iter" "mathcomp.boot.ssrnat.homo_leq" "mathcomp.boot.finset.subset_iterS" "mathcomp.boot.fintype.subset_trans" "mathcomp.boot.fintype.subxx_hint".
Elpi boot_pass2 "mathcomp.boot.finset.iter_sub_fix" "mathcomp.boot.finset.fixsetKn" "mathcomp.boot.ssrnat.iterD" "mathcomp.boot.ssrnat.ltnW" "mathcomp.boot.ssrnat.subnK" "mathcomp.boot.finset.subset_iter" "mathcomp.boot.fintype.subxx_hint".
Elpi boot_pass2 "mathcomp.boot.finset.fix_order_le_max" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.finset.fix_order_proof" "Corelib.ssr.ssrbool.is_true_true".
Elpi boot_pass2 "mathcomp.boot.finset.in_iter_fix_orderE" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.finset.fix_order_proof" "mathcomp.boot.finset.in_set" "Corelib.ssr.ssrbool.negP" "Corelib.ssr.ssrbool.negPf".
Elpi boot_pass2 "mathcomp.boot.finset.fix_order_gt0" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.finset.fix_order_proof" "mathcomp.boot.finset.in_set" "Corelib.ssr.ssrbool.negP" "Corelib.ssr.ssrbool.negPf".
Elpi boot_pass2 "mathcomp.boot.finset.in_iter_fixE" "Corelib.ssr.ssrbool.contraNF" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.finset.fix_order_proof" "Corelib.ssr.ssrbool.idP" "mathcomp.boot.finset.in_set" "mathcomp.boot.finset.iter_sub_fix" "Corelib.ssr.ssrbool.negP" "mathcomp.boot.fintype.subsetP" "mathcomp.boot.finset.subset_iter".
Elpi boot_pass2 "mathcomp.boot.finset.in_iter" "mathcomp.boot.finset.fix_order_gt0" "mathcomp.boot.finset.in_iter_fixE" "Corelib.ssr.ssrbool.is_true_true".
Elpi boot_pass2 "mathcomp.boot.finset.notin_iter" "mathcomp.boot.finset.in_iter_fixE" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.ssrnat.ltnNge" "Corelib.ssr.ssrbool.negb_and" "Corelib.ssr.ssrbool.orbC".
Elpi boot_pass2 "mathcomp.boot.finset.fix_order_small" "Corelib.ssr.ssrbool.andP" "mathcomp.boot.finset.in_iter_fixE".
Elpi boot_pass2 "mathcomp.boot.finset.fix_order_big" "mathcomp.boot.finset.fix_order_gt0" "mathcomp.boot.finset.in_iter_fixE" "mathcomp.boot.ssrnat.ltnNge".
Elpi boot_pass2 "mathcomp.boot.finset.funsetC_mono" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.finset.setCK" "mathcomp.boot.finset.subCset".
Elpi boot_pass2 "mathcomp.boot.finset.cofixsetK" "mathcomp.boot.finset.fixsetK" "mathcomp.boot.finset.funsetC_mono" "mathcomp.boot.finset.setCK".
Elpi boot_pass2 "mathcomp.boot.finset.maxset_cofix" "mathcomp.boot.eqtype.can2_eq" "mathcomp.boot.finset.funsetC_mono" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.finset.maxminset" "mathcomp.boot.finset.minset_eq" "mathcomp.boot.finset.minset_fix" "mathcomp.boot.finset.setCK".
Elpi boot_pass2 "mathcomp.boot.finset.card_fprod" "mathcomp.boot.bigop.big_image" "mathcomp.boot.fintype.bij_eq_card" "mathcomp.boot.finfun.card_family" "mathcomp.boot.fintype.card_sig" "mathcomp.boot.fintype.card_sub" "mathcomp.boot.bigop.eq_bigr" "Corelib.ssr.ssrfun.esym" "mathcomp.boot.bigop.foldrE" "mathcomp.boot.eqtype.tag_with_bij".
Elpi boot_pass2 "mathcomp.boot.finset.big_tag_cond" "mathcomp.boot.bigop.big_sub_cond" "mathcomp.boot.bigop.eq_big" "Corelib.ssr.ssrbool.onW_bij" "mathcomp.boot.bigop.reindex" "mathcomp.boot.eqtype.tag_with_bij" "mathcomp.boot.eqtype.untagE".
Elpi boot_pass2 "mathcomp.boot.finset.big_tag" "Corelib.ssr.ssrunder.Under_rel.Under_rel_from_rel" "Corelib.ssr.ssrbool.andbT" "mathcomp.boot.finset.big_tag_cond" "Corelib.ssr.ssrclasses.eq_Reflexive" "mathcomp.boot.bigop.eq_bigl" "Corelib.ssr.ssrunder.Under_rel.under_rel_done" "mathcomp.boot.eqtype.untag_cst".
Elpi boot_pass2 "mathcomp.boot.finset.big_fprod_dep" "mathcomp.boot.bigop.big_sub_cond" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.bigop.eq_bigr" "Corelib.ssr.ssrfun.esym" "mathcomp.boot.fintype.forallPP" "mathcomp.boot.finfun.of_family_tagged_with_bij" "Corelib.ssr.ssrbool.onW_bij" "mathcomp.boot.bigop.reindex" "mathcomp.boot.eqtype.untagE" "mathcomp.boot.eqtype.valP".
Elpi boot_pass2 "mathcomp.boot.finset.big_fprod" "mathcomp.boot.finset.big_fprod_dep" "mathcomp.boot.bigop.big_mkcondr".
