From Meson Require Import MesonFO.
From mathcomp Require Import all_boot.
Lemma mathcomp_boot_choice_choice_correct_subdef_lemmas : ltac:(let t := type of @mathcomp.boot.choice.choice_correct_subdef in exact t). Proof. meson [@mathcomp.boot.choice.hasChoice.choice_correct_subdef]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.choice.choice_correct_subdef lemmas". Abort.
Print Assumptions mathcomp_boot_choice_choice_correct_subdef_lemmas.
Lemma mathcomp_boot_choice_choice_extensional_subdef_lemmas : ltac:(let t := type of @mathcomp.boot.choice.choice_extensional_subdef in exact t). Proof. meson [@mathcomp.boot.choice.hasChoice.choice_extensional_subdef]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.choice.choice_extensional_subdef lemmas". Abort.
Print Assumptions mathcomp_boot_choice_choice_extensional_subdef_lemmas.
Lemma mathcomp_boot_choice_pickleK_lemmas : ltac:(let t := type of @mathcomp.boot.choice.pickleK in exact t). Proof. meson [@mathcomp.boot.choice.Choice_isCountable.pickleK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.choice.pickleK lemmas". Abort.
Print Assumptions mathcomp_boot_choice_pickleK_lemmas.
Lemma mathcomp_boot_choice_pickle_seqK_lemmas : ltac:(let t := type of @mathcomp.boot.choice.pickle_seqK in exact t). Proof. meson [@mathcomp.boot.choice.CodeSeq.codeK; @mathcomp.boot.seq.map_pK; @mathcomp.boot.choice.pickleK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.choice.pickle_seqK lemmas". Abort.
Print Assumptions mathcomp_boot_choice_pickle_seqK_lemmas.
Lemma mathcomp_boot_choice_pickle_taggedK_lemmas : ltac:(let t := type of @mathcomp.boot.choice.pickle_taggedK in exact t). Proof. meson [@mathcomp.boot.choice.CodeSeq.codeK; @mathcomp.boot.choice.pickleK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.choice.pickle_taggedK lemmas". Abort.
Print Assumptions mathcomp_boot_choice_pickle_taggedK_lemmas.
Lemma mathcomp_boot_choice_nat_pickleK_alone : ltac:(let t := type of @mathcomp.boot.choice.nat_pickleK in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.choice.nat_pickleK alone". Abort.
Print Assumptions mathcomp_boot_choice_nat_pickleK_alone.
