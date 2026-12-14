(* All benchmark problems proved by [meson]; [run.sh] reads the output of
   [Time Qed], [Print Assumptions], [meson_info] and [term_size]. *)

From elpi Require Import elpi.
From Meson Require Import TermSize Meson Problems.

(* [meson_info "c"] prints [CERT c N CLAUSES M]: N is the number of nodes
   (Red and Ext) of the certificate used in the proof of the constant c,
   M the number of clauses of the goal. *)
Elpi Command meson_info.
Elpi Accumulate lp:{{
pred size i:term, o:int.
size {{ Red }} 1 :- !.
size {{ Ext _ lp:Ts }} N :- !, size Ts M, N is M + 1.
size {{ Done }} 0 :- !.
size {{ Next lp:T lp:Ts }} N :- !, size T A, size Ts B, N is A + B.
size {{ Tableau _ lp:Ts }} N :- !, size Ts N.
size {{ Split _ lp:P1 lp:P2 }} N :- !, size P1 A, size P2 B, N is A + B.

pred cert i:term, o:term, o:term.
cert (app [{{ meson_sound }}, _, F, Ts | _]) F Ts :- !.
cert (app L) F Ts :- std.exists L (t\ cert t F Ts), !.
cert (fun _ _ B) F Ts :- pi x\ cert (B x) F Ts.
cert (let _ _ B _) F Ts :- cert B F Ts.

pred int i:term, o:int.
int {{ O }} 0.
int {{ S lp:T }} N :- int T M, N is M + 1.

main [str S] :-
  coq.locate S (const C), coq.env.const-body C (some B),
  cert B F Ts, size Ts N,
  coq.reduction.vm.norm {{ seq.size (cnf false lp:F) }} _ M, int M K,
  coq.say "CERT" S N "CLAUSES" K.
}}.
Lemma p1_meson : p1. Proof. unfold p1. meson. Time Qed.
Print Assumptions p1_meson.
Elpi meson_info "p1_meson".
Elpi term_size "p1_meson".

Lemma p2_meson : p2. Proof. unfold p2. meson. Time Qed.
Print Assumptions p2_meson.
Elpi meson_info "p2_meson".
Elpi term_size "p2_meson".

Lemma p3_meson : p3. Proof. unfold p3. meson. Time Qed.
Print Assumptions p3_meson.
Elpi meson_info "p3_meson".
Elpi term_size "p3_meson".

Lemma p4_meson : p4. Proof. unfold p4. meson. Time Qed.
Print Assumptions p4_meson.
Elpi meson_info "p4_meson".
Elpi term_size "p4_meson".

Lemma p5_meson : p5. Proof. unfold p5. meson. Time Qed.
Print Assumptions p5_meson.
Elpi meson_info "p5_meson".
Elpi term_size "p5_meson".

Lemma p6_meson : p6. Proof. unfold p6. meson. Time Qed.
Print Assumptions p6_meson.
Elpi meson_info "p6_meson".
Elpi term_size "p6_meson".

Lemma p7_meson : p7. Proof. unfold p7. meson. Time Qed.
Print Assumptions p7_meson.
Elpi meson_info "p7_meson".
Elpi term_size "p7_meson".

Lemma p8_meson : p8. Proof. unfold p8. meson. Time Qed.
Print Assumptions p8_meson.
Elpi meson_info "p8_meson".
Elpi term_size "p8_meson".

Lemma p9_meson : p9. Proof. unfold p9. meson. Time Qed.
Print Assumptions p9_meson.
Elpi meson_info "p9_meson".
Elpi term_size "p9_meson".

Lemma p10_meson : p10. Proof. unfold p10. meson. Time Qed.
Print Assumptions p10_meson.
Elpi meson_info "p10_meson".
Elpi term_size "p10_meson".

Lemma p11_meson : p11. Proof. unfold p11. meson. Time Qed.
Print Assumptions p11_meson.
Elpi meson_info "p11_meson".
Elpi term_size "p11_meson".

Lemma p12_meson : p12. Proof. unfold p12. meson. Time Qed.
Print Assumptions p12_meson.
Elpi meson_info "p12_meson".
Elpi term_size "p12_meson".

Lemma p13_meson : p13. Proof. unfold p13. meson. Time Qed.
Print Assumptions p13_meson.
Elpi meson_info "p13_meson".
Elpi term_size "p13_meson".

Lemma p14_meson : p14. Proof. unfold p14. meson. Time Qed.
Print Assumptions p14_meson.
Elpi meson_info "p14_meson".
Elpi term_size "p14_meson".

Lemma p15_meson : p15. Proof. unfold p15. meson. Time Qed.
Print Assumptions p15_meson.
Elpi meson_info "p15_meson".
Elpi term_size "p15_meson".

Lemma p16_meson : p16. Proof. unfold p16. meson. Time Qed.
Print Assumptions p16_meson.
Elpi meson_info "p16_meson".
Elpi term_size "p16_meson".

Lemma p17_meson : p17. Proof. unfold p17. meson. Time Qed.
Print Assumptions p17_meson.
Elpi meson_info "p17_meson".
Elpi term_size "p17_meson".

Lemma m1_meson : m1. Proof. unfold m1. meson. Time Qed.
Print Assumptions m1_meson.
Elpi meson_info "m1_meson".
Elpi term_size "m1_meson".

Lemma m2_meson : m2. Proof. unfold m2. meson. Time Qed.
Print Assumptions m2_meson.
Elpi meson_info "m2_meson".
Elpi term_size "m2_meson".

Lemma m3_meson : m3. Proof. unfold m3. meson. Time Qed.
Print Assumptions m3_meson.
Elpi meson_info "m3_meson".
Elpi term_size "m3_meson".

Lemma m4_meson : m4. Proof. unfold m4. meson. Time Qed.
Print Assumptions m4_meson.
Elpi meson_info "m4_meson".
Elpi term_size "m4_meson".

Lemma m5_meson : m5. Proof. unfold m5. meson. Time Qed.
Print Assumptions m5_meson.
Elpi meson_info "m5_meson".
Elpi term_size "m5_meson".

Lemma m6_meson : m6. Proof. unfold m6. meson. Time Qed.
Print Assumptions m6_meson.
Elpi meson_info "m6_meson".
Elpi term_size "m6_meson".

Lemma m7_meson : m7. Proof. unfold m7. meson. Time Qed.
Print Assumptions m7_meson.
Elpi meson_info "m7_meson".
Elpi term_size "m7_meson".

Lemma m8_meson : m8. Proof. unfold m8. meson. Time Qed.
Print Assumptions m8_meson.
Elpi meson_info "m8_meson".
Elpi term_size "m8_meson".

Lemma m9_meson : m9. Proof. unfold m9. meson. Time Qed.
Print Assumptions m9_meson.
Elpi meson_info "m9_meson".
Elpi term_size "m9_meson".

Lemma m10_meson : m10. Proof. unfold m10. meson. Time Qed.
Print Assumptions m10_meson.
Elpi meson_info "m10_meson".
Elpi term_size "m10_meson".

Lemma m11_meson : m11. Proof. unfold m11. meson. Time Qed.
Print Assumptions m11_meson.
Elpi meson_info "m11_meson".
Elpi term_size "m11_meson".

