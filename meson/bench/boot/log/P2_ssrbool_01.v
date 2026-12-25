From Meson Require Import MesonFO.
From Meson.bench.boot Require Import Pass2.
From mathcomp Require Import all_boot. Set Printing Width 1000.
Goal ltac:(let t := type of @Corelib.ssr.ssrbool.can_mono_in in exact t). Proof. Fail (cut True; [intros _; once (time "Corelib.ssr.ssrbool.can_mono_in noschema" (timeout 5 (solve [meson [@Corelib.ssr.ssrbool.inPhantom; @Corelib.ssr.ssrbool.onPhantom]]))) | ]; fail). Abort.
Goal ltac:(let t := type of @Corelib.ssr.ssrbool.in_onS_can in exact t). Proof. Fail (cut True; [intros _; once (time "Corelib.ssr.ssrbool.in_onS_can noschema" (timeout 5 (solve [meson [@Corelib.ssr.ssrbool.inPhantom; @Corelib.ssr.ssrbool.onPhantom]]))) | ]; fail). Abort.
Goal ltac:(let t := type of @Corelib.ssr.ssrbool.inj_can_sym_in_on in exact t). Proof. Fail (cut True; [intros _; once (time "Corelib.ssr.ssrbool.inj_can_sym_in_on noschema" (timeout 5 (solve [meson [@Corelib.ssr.ssrbool.inPhantom; @Corelib.ssr.ssrbool.onPhantom]]))) | ]; fail). Abort.
