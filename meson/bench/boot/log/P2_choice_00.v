From Meson Require Import MesonFO.
From Meson.bench.boot Require Import Pass2.
From mathcomp Require Import all_boot. Set Printing Width 1000.
Goal ltac:(let t := type of @mathcomp.boot.choice.CodeSeq.gtn_decode in exact t). Proof. Fail (cut True; [intros _; once (time "mathcomp.boot.choice.CodeSeq.gtn_decode noschema" (timeout 5 (solve [meson [@mathcomp.boot.choice.CodeSeq.decodeK; @mathcomp.boot.choice.CodeSeq.ltn_code]]))) | ]; fail). Abort.
Goal ltac:(let t := type of @mathcomp.boot.choice.eq_xchoose in exact t). Proof. Fail (cut True; [intros _; once (time "mathcomp.boot.choice.eq_xchoose beqiff" (timeout 5 (solve [meson [@mathcomp.boot.choice.choice_complete_subdef; @mathcomp.boot.choice.choice_extensional_subdef; @mathcomp.boot.ssrnat.eqn_leq; (fun x0 x1 => meson_beq_iff (@mathcomp.boot.ssrnat.eqn_leq x0 x1))]]))) | ]; fail). Abort.
Goal ltac:(let t := type of @mathcomp.boot.choice.chooseP in exact t). Proof. Fail (cut True; [intros _; once (time "mathcomp.boot.choice.chooseP noschema" (timeout 5 (solve [meson [@mathcomp.boot.eqtype.insubT; @mathcomp.boot.choice.xchooseP]]))) | ]; fail). Abort.
