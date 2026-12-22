From Meson Require Import MesonFO.
From mathcomp Require Import all_boot.
Set Printing Width 1000.
Goal ltac:(let t := type of @mathcomp.boot.nmodule.Algebra.raddf_eq0 in exact t). Proof. Fail (cut True; [intros _; once (time "mathcomp.boot.nmodule.Algebra.raddf_eq0 idP" (timeout 5 (solve [intros; apply/idP/idP; meson [@mathcomp.boot.monoid.gmulf_eq1]]))) | ]; fail). Abort.
Goal ltac:(let t := type of @mathcomp.boot.nmodule.Algebra.rpredBC in exact t). Proof. Fail (cut True; [intros _; once (time "mathcomp.boot.nmodule.Algebra.rpredBC idP" (timeout 5 (solve [intros; apply/idP/idP; meson [@mathcomp.boot.monoid.gpredFC]]))) | ]; fail). Abort.
Goal ltac:(let t := type of @mathcomp.boot.nmodule.Algebra.rpredDr in exact t). Proof. Fail (cut True; [intros _; once (time "mathcomp.boot.nmodule.Algebra.rpredDr idP" (timeout 5 (solve [intros; apply/idP/idP; meson [@mathcomp.boot.monoid.gpredMr]]))) | ]; fail). Abort.
Goal ltac:(let t := type of @mathcomp.boot.nmodule.Algebra.rpredDl in exact t). Proof. Fail (cut True; [intros _; once (time "mathcomp.boot.nmodule.Algebra.rpredDl idP" (timeout 5 (solve [intros; apply/idP/idP; meson [@mathcomp.boot.monoid.gpredMl]]))) | ]; fail). Abort.
Goal ltac:(let t := type of @mathcomp.boot.nmodule.Algebra.rpredBr in exact t). Proof. Fail (cut True; [intros _; once (time "mathcomp.boot.nmodule.Algebra.rpredBr idP" (timeout 5 (solve [intros; apply/idP/idP; meson [@mathcomp.boot.monoid.gpredFr]]))) | ]; fail). Abort.
Goal ltac:(let t := type of @mathcomp.boot.nmodule.Algebra.rpredBl in exact t). Proof. Fail (cut True; [intros _; once (time "mathcomp.boot.nmodule.Algebra.rpredBl idP" (timeout 5 (solve [intros; apply/idP/idP; meson [@mathcomp.boot.monoid.gpredFl]]))) | ]; fail). Abort.
