From Meson.bench.boot Require Import Pass2.
Elpi boot_pass2 "mathcomp.boot.eqtype.eq_sym" "mathcomp.boot.eqtype.eqP".
Elpi boot_pass2 "mathcomp.boot.eqtype.contra_eqF" "Corelib.ssr.ssrbool.contraTF" "mathcomp.boot.eqtype.eqP".
Elpi boot_pass2 "mathcomp.boot.eqtype.contra_neqN" "Corelib.ssr.ssrbool.contraNN" "mathcomp.boot.eqtype.eq_refl".
Elpi boot_pass2 "mathcomp.boot.eqtype.contra_neqF" "Corelib.ssr.ssrbool.contraNF" "mathcomp.boot.eqtype.eq_refl".
Elpi boot_pass2 "mathcomp.boot.eqtype.contra_neqT" "Corelib.ssr.ssrbool.contraNT" "mathcomp.boot.eqtype.eq_refl".
Elpi boot_pass2 "mathcomp.boot.eqtype.contra_neq_not" "Corelib.ssr.ssrbool.contraNnot" "mathcomp.boot.eqtype.eq_refl".
Elpi boot_pass2 "mathcomp.boot.eqtype.contra_neq" "mathcomp.boot.eqtype.contraNneq" "mathcomp.boot.eqtype.eq_refl".
Elpi boot_pass2 "mathcomp.boot.eqtype.contra_neq_eq" "mathcomp.boot.eqtype.contraNeq" "mathcomp.boot.eqtype.eq_refl".
Elpi boot_pass2 "mathcomp.boot.eqtype.eq_irrelevance" "Corelib.ssr.ssrfun.can_inj" "mathcomp.boot.eqtype.eqP" "Corelib.ssr.ssrfun.esym" "Corelib.ssr.ssrfun.etrans".
Elpi boot_pass2 "mathcomp.boot.eqtype.eqb_negLR" "mathcomp.boot.eqtype.eq_sym".
Elpi boot_pass2 "mathcomp.boot.eqtype.inj_eq" "mathcomp.boot.eqtype.eqP".
Elpi boot_pass2 "mathcomp.boot.eqtype.inj_in_eq" "mathcomp.boot.eqtype.eqP" "Corelib.ssr.ssrbool.inPhantom".
Elpi boot_pass2 "mathcomp.boot.eqtype.eq_frel".
Elpi boot_pass2 "mathcomp.boot.eqtype.invariant_comp" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.eqtype.eq_refl".
Elpi boot_pass2 "mathcomp.boot.eqtype.invariant_inj" "mathcomp.boot.eqtype.inj_eq".
Elpi boot_pass2 "mathcomp.boot.eqtype.dfwith_in" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.eqtype.eq_axiomK".
Elpi boot_pass2 "mathcomp.boot.eqtype.dfwith_out" "mathcomp.boot.eqtype.eqP".
Elpi boot_pass2 "mathcomp.boot.eqtype.isSub.SubK_subproof".
Elpi boot_pass2 "mathcomp.boot.eqtype.insubT" "mathcomp.boot.eqtype.SubK" "mathcomp.boot.eqtype.bool_irrelevance" "Corelib.ssr.ssrbool.negP".
Elpi boot_pass2 "mathcomp.boot.eqtype.insubF" "Corelib.ssr.ssrbool.idP".
Elpi boot_pass2 "mathcomp.boot.eqtype.isSome_insub" "Corelib.ssr.ssrfun.fsym" "Corelib.ssr.ssrbool.negPf".
Elpi boot_pass2 "mathcomp.boot.eqtype.insubK".
Elpi boot_pass2 "mathcomp.boot.eqtype.valP" "mathcomp.boot.eqtype.SubK".
Elpi boot_pass2 "mathcomp.boot.eqtype.valK" "mathcomp.boot.eqtype.SubK" "mathcomp.boot.eqtype.insubT".
Elpi boot_pass2 "mathcomp.boot.eqtype.valKd" "mathcomp.boot.eqtype.valK".
Elpi boot_pass2 "mathcomp.boot.eqtype.val_insubd" "Corelib.ssr.ssrbool.negPf".
Elpi boot_pass2 "mathcomp.boot.eqtype.insubdK" "Corelib.ssr.ssrbool.inPhantom" "mathcomp.boot.eqtype.val_insubd".
Elpi boot_pass2 "mathcomp.boot.eqtype.insub_eqE" "mathcomp.boot.eqtype.insubF" "mathcomp.boot.eqtype.insubT".
Elpi boot_pass2 "mathcomp.boot.eqtype.val_eqE" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.eqtype.val_eqP".
Elpi boot_pass2 "mathcomp.boot.eqtype.pair_eq1" "Corelib.ssr.ssrbool.andP".
Elpi boot_pass2 "mathcomp.boot.eqtype.pair_eq2" "Corelib.ssr.ssrbool.andP".
Elpi boot_pass2 "mathcomp.boot.eqtype.tagged_asE" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.eqtype.eq_axiomK".
Elpi boot_pass2 "mathcomp.boot.eqtype.eq_from_Tagged" "Corelib.ssr.ssrfun.congr1" "mathcomp.boot.eqtype.tagged_asE".
Elpi boot_pass2 "mathcomp.boot.eqtype.etaggedK" "mathcomp.boot.ssrfun.taggedK".
Elpi boot_pass2 "mathcomp.boot.eqtype.tag_withK" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.eqtype.eq_axiomK" "mathcomp.boot.eqtype.valP".
Elpi boot_pass2 "mathcomp.boot.eqtype.tag_with_bij" "mathcomp.boot.eqtype.tag_withK" "mathcomp.boot.eqtype.untag_withK".
Elpi boot_pass2 "mathcomp.boot.eqtype.untag_with_bij" "mathcomp.boot.eqtype.tag_withK" "mathcomp.boot.eqtype.untag_withK".
Elpi boot_pass2 "mathcomp.boot.eqtype.untagE" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.eqtype.eq_irrelevance".
Elpi boot_pass2 "mathcomp.boot.eqtype.untag_dflt" "mathcomp.boot.eqtype.eqP".
Elpi boot_pass2 "mathcomp.boot.eqtype.untag_cst" "mathcomp.boot.eqtype.eqP".
Elpi boot_pass2 "mathcomp.boot.eqtype.eq_Tagged" "mathcomp.boot.eqtype.eq_refl" "mathcomp.boot.eqtype.tag_eqE" "mathcomp.boot.eqtype.tagged_asE".
Elpi boot_pass2 "mathcomp.boot.eqtype.aRE_subproof".
Elpi boot_pass2 "mathcomp.boot.eqtype.rRE_subproof".
Elpi boot_pass2 "mathcomp.boot.eqtype.homoW_in" "mathcomp.boot.eqtype.aRE_subproof" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.eqtype.eq_refl" "Corelib.ssr.ssrbool.inPhantom" "Corelib.ssr.ssrbool.is_true_true" "Corelib.ssr.ssrbool.orP" "Corelib.ssr.ssrbool.orbC" "mathcomp.boot.eqtype.rRE_subproof".
Elpi boot_pass2 "mathcomp.boot.eqtype.inj_homo_in" "Corelib.ssr.ssrbool.andP" "Corelib.ssr.ssrbool.andbT" "mathcomp.boot.eqtype.contra_neq" "Corelib.ssr.ssrbool.inPhantom".
Elpi boot_pass2 "mathcomp.boot.eqtype.mono_inj_in" "Corelib.ssr.ssrbool.inPhantom" "Corelib.ssr.ssrbool.is_true_true".
Elpi boot_pass2 "mathcomp.boot.eqtype.anti_mono_in" "Corelib.ssr.ssrbool.inPhantom" "mathcomp.boot.eqtype.inj_in_eq" "mathcomp.boot.eqtype.mono_inj_in".
Elpi boot_pass2 "mathcomp.boot.eqtype.total_homo_mono_in" "mathcomp.boot.eqtype.aRE_subproof" "Corelib.ssr.ssrbool.andP" "mathcomp.boot.eqtype.contra_neqF" "mathcomp.boot.eqtype.eq_sym" "Corelib.ssr.ssrbool.inPhantom" "Corelib.ssr.ssrbool.is_true_true" "Corelib.ssr.ssrbool.negPf" "Corelib.ssr.ssrbool.orP" "Corelib.ssr.ssrbool.orbT" "mathcomp.boot.eqtype.rRE_subproof".
Elpi boot_pass2 "mathcomp.boot.eqtype.homoW" "mathcomp.boot.eqtype.aRE_subproof" "mathcomp.boot.eqtype.homoW_in" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.eqtype.rRE_subproof".
Elpi boot_pass2 "mathcomp.boot.eqtype.inj_homo" "mathcomp.boot.eqtype.inj_homo_in" "Corelib.ssr.ssrbool.is_true_true".
Elpi boot_pass2 "mathcomp.boot.eqtype.mono_inj" "Corelib.ssr.ssrbool.is_true_true".
Elpi boot_pass2 "mathcomp.boot.eqtype.anti_mono" "mathcomp.boot.eqtype.inj_eq" "mathcomp.boot.eqtype.mono_inj".
Elpi boot_pass2 "mathcomp.boot.eqtype.total_homo_mono" "mathcomp.boot.eqtype.aRE_subproof" "Corelib.ssr.ssrbool.inPhantom" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.eqtype.rRE_subproof" "mathcomp.boot.eqtype.total_homo_mono_in".
