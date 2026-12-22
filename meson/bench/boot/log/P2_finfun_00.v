From Meson Require Import MesonFO.
From Meson.bench.boot Require Import Pass2.
From mathcomp Require Import all_boot. Set Printing Width 1000.
Goal ltac:(let t := type of @mathcomp.boot.finfun.card_dep_ffun in exact t). Proof. Fail (cut True; [intros _; once (time "mathcomp.boot.finfun.card_dep_ffun noschema" (timeout 5 (solve [meson [@mathcomp.boot.finfun.card_family; @mathcomp.boot.fintype.eq_card; @Corelib.ssr.ssrfun.esym; @mathcomp.boot.finfun.familyP]]))) | ]; fail). Abort.
Goal ltac:(let t := type of @mathcomp.boot.finfun.card_ffun in exact t). Proof. Fail (cut True; [intros _; once (time "mathcomp.boot.finfun.card_ffun noschema" (timeout 5 (solve [meson [@mathcomp.boot.finfun.card_ffun_on; @mathcomp.boot.fintype.eq_card; @Corelib.ssr.ssrfun.esym; @mathcomp.boot.fintype.forallP]]))) | ]; fail). Abort.
