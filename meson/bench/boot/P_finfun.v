From Meson Require Import MesonFO.
From mathcomp Require Import all_boot.
Lemma mathcomp_boot_finfun_codom_tffun_alone : ltac:(let t := type of @mathcomp.boot.finfun.codom_tffun in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finfun.codom_tffun alone". Abort.
Print Assumptions mathcomp_boot_finfun_codom_tffun_alone.
Lemma mathcomp_boot_finfun_tfgraph_inj_lemmas : ltac:(let t := type of @mathcomp.boot.finfun.tfgraph_inj in exact t). Proof. meson [@Corelib.ssr.ssrfun.pcan_inj; @mathcomp.boot.finfun.tfgraphK]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finfun.tfgraph_inj lemmas". Abort.
Print Assumptions mathcomp_boot_finfun_tfgraph_inj_lemmas.
Lemma mathcomp_boot_finfun_codom_ffun_alone : ltac:(let t := type of @mathcomp.boot.finfun.codom_ffun in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finfun.codom_ffun alone". Abort.
Print Assumptions mathcomp_boot_finfun_codom_ffun_alone.
Lemma mathcomp_boot_finfun_tagged_tfgraph_lemmas : ltac:(let t := type of @mathcomp.boot.finfun.tagged_tfgraph in exact t). Proof. meson [@mathcomp.boot.seq.map_comp]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finfun.tagged_tfgraph lemmas". Abort.
Print Assumptions mathcomp_boot_finfun_tagged_tfgraph_lemmas.
Lemma mathcomp_boot_finfun_eq_ffun_lemmas : ltac:(let t := type of @mathcomp.boot.finfun.eq_ffun in exact t). Proof. meson [@mathcomp.boot.finfun.eq_dffun]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finfun.eq_ffun lemmas". Abort.
Print Assumptions mathcomp_boot_finfun_eq_ffun_lemmas.
Lemma mathcomp_boot_finfun_fgraph_codom_alone : ltac:(let t := type of @mathcomp.boot.finfun.fgraph_codom in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finfun.fgraph_codom alone". Abort.
Print Assumptions mathcomp_boot_finfun_fgraph_codom_alone.
Lemma mathcomp_boot_finfun_fgraph_codom_lemmas : ltac:(let t := type of @mathcomp.boot.finfun.fgraph_codom in exact t). Proof. meson [@mathcomp.boot.finfun.codom_ffun; @Corelib.ssr.ssrfun.esym; @mathcomp.boot.eqtype.val_inj]. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finfun.fgraph_codom lemmas". Abort.
Print Assumptions mathcomp_boot_finfun_fgraph_codom_lemmas.
Lemma mathcomp_boot_finfun_supportE_alone : ltac:(let t := type of @mathcomp.boot.finfun.supportE in exact t). Proof. meson []. Qed.
Goal True. idtac "AXFOR mathcomp.boot.finfun.supportE alone". Abort.
Print Assumptions mathcomp_boot_finfun_supportE_alone.
