(* Regression test: attempts of the boot scan on which meson made Rocq raise
   an anomaly (an error that [try] does not catch, so this file would not
   compile).  meson must succeed or fail cleanly on them.
   - subset_le_big_cond, sub_le_big_seq: "in retyping: Not a sort", Rocq's
     unification given an atom whose λ-binder has an unknown type
     ([type-binders] in MesonFO.v);
   - path.cycle_all2rel_in, bench/MesonWhy.v: "in retyping: Not a sort" as
     above ([open-binder] in MesonWhy.v);
   - big_nat_recr: "conversion was given unreduced term (FLambda)", an atom
     built by Elpi's unification with a part of the wrong type ([typed] in
     MesonFO.v). *)
From Meson Require Import MesonFO MesonWhy.
From mathcomp Require Import all_boot.
From elpi Require Import elpi.

Goal ltac:(let t := type of @finset.subset_le_big_cond in exact t).
Proof. Time try timeout 5 meson [@finset.in_set; @bigop.sub_le_big; @fintype.subsetP]. Abort.

Goal ltac:(let t := type of @bigop.sub_le_big_seq in exact t).
Proof.
Time try timeout 5 meson [@andP; @bigop.big_AC_mk_monoid; @bigop.big_mask; @bigop.big_tnth;
  @seq.count_subseqP; @is_true_true; @bigop.SemiGroup.opA; @bigop.SemiGroup.opC;
  @bigop.perm_big; @bigop.sub_le_big; @seq.subseqP].
Abort.

Goal ltac:(let t := type of @bigop.big_nat_recr in exact t).
Proof. Time try timeout 5 meson [@bigop.big_cat_nat; @bigop.big_nat1; @is_true_true; @ssrnat.leqnSn]. Abort.

Goal ltac:(let t := type of @path.cycle_all2rel_in in exact t).
Proof. intros. Time try timeout 5 elpi meson_why "mathcomp.boot.path.cycle_all2rel_in" (@mathcomp.boot.seq.allrel_mapl) (@mathcomp.boot.seq.allrel_mapr) (@mathcomp.boot.path.cycle_all2rel) (@mathcomp.boot.path.cycle_map) (@Corelib.ssr.ssrbool.in3_sig) (@Corelib.ssr.ssrbool.inPhantom). Abort.
