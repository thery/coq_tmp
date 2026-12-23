From Meson.bench.boot Require Import Pass2.
Elpi boot_pass2 "mathcomp.boot.generic_quotient.isQuotient.repr_ofK_subproof".
Elpi boot_pass2 "mathcomp.boot.generic_quotient.pi.unlock".
Elpi boot_pass2 "mathcomp.boot.generic_quotient.mpi.unlock".
Elpi boot_pass2 "mathcomp.boot.generic_quotient.repr.unlock".
Elpi boot_pass2 "mathcomp.boot.generic_quotient.reprK" "mathcomp.boot.generic_quotient.repr_ofK".
Elpi boot_pass2 "mathcomp.boot.generic_quotient.mpiE".
Elpi boot_pass2 "mathcomp.boot.generic_quotient.equal_toE".
Elpi boot_pass2 "mathcomp.boot.generic_quotient.pi_morph1" "mathcomp.boot.generic_quotient.equal_toE".
Elpi boot_pass2 "mathcomp.boot.generic_quotient.pi_morph2" "mathcomp.boot.generic_quotient.equal_toE".
Elpi boot_pass2 "mathcomp.boot.generic_quotient.pi_mono2" "mathcomp.boot.generic_quotient.equal_toE".
Elpi boot_pass2 "mathcomp.boot.generic_quotient.pi_morph11" "mathcomp.boot.generic_quotient.equal_toE".
Elpi boot_pass2 "mathcomp.boot.generic_quotient.eq_lock" "Corelib.ssr.ssrfun.frefl".
Elpi boot_pass2 "mathcomp.boot.generic_quotient.isEqQuotient.pi_eq_quot".
Elpi boot_pass2 "mathcomp.boot.generic_quotient.pi_eq_quot" "mathcomp.boot.generic_quotient.isEqQuotient.pi_eq_quot".
Elpi boot_pass2 "mathcomp.boot.generic_quotient.left_trans" "Corelib.ssr.ssrbool.idP".
Elpi boot_pass2 "mathcomp.boot.generic_quotient.right_trans" "mathcomp.boot.generic_quotient.left_trans".
Elpi boot_pass2 "mathcomp.boot.generic_quotient.equiv_class".
Elpi boot_pass2 "mathcomp.boot.generic_quotient.equiv_refl".
Elpi boot_pass2 "mathcomp.boot.generic_quotient.equiv_sym".
Elpi boot_pass2 "mathcomp.boot.generic_quotient.equiv_trans".
Elpi boot_pass2 "mathcomp.boot.generic_quotient.eq_op_trans" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.eqtype.eq_refl".
Elpi boot_pass2 "mathcomp.boot.generic_quotient.encModRelClass".
Elpi boot_pass2 "mathcomp.boot.generic_quotient.encModRelP".
Elpi boot_pass2 "mathcomp.boot.generic_quotient.encModRelE".
Elpi boot_pass2 "mathcomp.boot.generic_quotient.enc_mod_rel_is_equiv" "mathcomp.boot.generic_quotient.encModRelE" "mathcomp.boot.generic_quotient.equiv_refl" "mathcomp.boot.generic_quotient.equiv_sym" "mathcomp.boot.generic_quotient.equiv_trans".
Elpi boot_pass2 "mathcomp.boot.generic_quotient.encModEquivP" "mathcomp.boot.generic_quotient.encModRelE" "mathcomp.boot.generic_quotient.encModRelP" "mathcomp.boot.generic_quotient.equiv_refl" "Corelib.ssr.ssrbool.is_true_true".
Elpi boot_pass2 "mathcomp.boot.generic_quotient.encoded_equiv_is_equiv" "mathcomp.boot.generic_quotient.encoded_equivE" "mathcomp.boot.generic_quotient.equiv_refl" "mathcomp.boot.generic_quotient.equiv_sym" "mathcomp.boot.generic_quotient.equiv_trans".
Elpi boot_pass2 "mathcomp.boot.generic_quotient.EquivQuot.canon_id" "mathcomp.boot.choice.chooseP" "mathcomp.boot.choice.choose_id" "mathcomp.boot.choice.eq_choose" "mathcomp.boot.eqtype.eq_refl" "mathcomp.boot.generic_quotient.equiv_ltrans" "mathcomp.boot.generic_quotient.equiv_refl" "mathcomp.boot.generic_quotient.equiv_sym" "Corelib.ssr.ssrbool.is_true_true".
Elpi boot_pass2 "mathcomp.boot.generic_quotient.EquivQuot.ereprK" "mathcomp.boot.generic_quotient.EquivQuot.canon_id" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.eqtype.val_inj" "mathcomp.boot.eqtype.vrefl_rect".
Elpi boot_pass2 "mathcomp.boot.generic_quotient.EquivQuot.equivQTP" "mathcomp.boot.generic_quotient.encModEquivP" "mathcomp.boot.generic_quotient.EquivQuot.ereprK" "Corelib.ssr.ssrbool.is_true_true" "mathcomp.boot.generic_quotient.EquivQuot.pi_CD".
Elpi boot_pass2 "mathcomp.boot.generic_quotient.EquivQuot.eqmodE" "mathcomp.boot.eqtype.eqP" "mathcomp.boot.generic_quotient.EquivQuot.eqmodP" "Corelib.ssr.ssrbool.sameP".
Elpi boot_pass2 "mathcomp.boot.generic_quotient.defaultEncModRelClass".
