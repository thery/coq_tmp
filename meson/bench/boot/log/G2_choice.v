From Meson.bench.boot Require Import Pass2.
Elpi boot_pass2 "mathcomp.boot.choice.CodeSeq.gtn_decode" "mathcomp.boot.choice.CodeSeq.decodeK" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.choice.CodeSeq.ltn_code".
Elpi boot_pass2 "mathcomp.boot.choice.seq_of_optK".
Elpi boot_pass2 "mathcomp.boot.choice.tag_of_pairK".
Elpi boot_pass2 "mathcomp.boot.choice.pair_of_tagK".
Elpi boot_pass2 "mathcomp.boot.choice.opair_of_sumK".
Elpi boot_pass2 "mathcomp.boot.choice.bool_of_unitK".
Elpi boot_pass2 "mathcomp.boot.choice.GenTree.tree_ind".
Elpi boot_pass2 "mathcomp.boot.choice.hasChoice.choice_correct_subdef".
Elpi boot_pass2 "mathcomp.boot.choice.hasChoice.choice_complete_subdef".
Elpi boot_pass2 "mathcomp.boot.choice.hasChoice.choice_extensional_subdef".
Elpi boot_pass2 "mathcomp.boot.choice.choice_complete_subdef" "mathcomp.boot.choice.hasChoice.choice_complete_subdef".
Elpi boot_pass2 "mathcomp.boot.choice.xchooseP" "mathcomp.boot.choice.choice_complete_subdef" "mathcomp.boot.choice.choice_correct_subdef".
Elpi boot_pass2 "mathcomp.boot.choice.eq_xchoose" "mathcomp.boot.choice.choice_complete_subdef" "mathcomp.boot.choice.choice_extensional_subdef" "mathcomp.boot.ssrnat.eqn_leq".
Elpi boot_pass2 "mathcomp.boot.choice.chooseP" "mathcomp.boot.eqtype.insubT" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.choice.xchooseP".
Elpi boot_pass2 "mathcomp.boot.choice.choose_id" "mathcomp.boot.choice.eq_xchoose" "Corelib.ssr.ssrfun.frefl" "mathcomp.boot.eqtype.insubT".
Elpi boot_pass2 "mathcomp.boot.choice.eq_choose" "mathcomp.boot.choice.eq_xchoose" "mathcomp.boot.eqtype.insubN" "mathcomp.boot.eqtype.insubT".
Elpi boot_pass2 "mathcomp.boot.choice.Choice_isCountable.pickleK".
Elpi boot_pass2 "mathcomp.boot.choice.isCountable.pickleK".
Elpi boot_pass2 "mathcomp.boot.choice.pickle_invK" "mathcomp.boot.eqtype.eqP".
Elpi boot_pass2 "mathcomp.boot.choice.pickleK_inv" "mathcomp.boot.eqtype.eq_refl" "mathcomp.boot.choice.pickleK".
Elpi boot_pass2 "mathcomp.boot.choice.pcan_pickleK" "mathcomp.boot.choice.pickleK".
