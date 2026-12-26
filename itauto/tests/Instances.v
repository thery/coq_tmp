From mathcomp Require Import boot.
From ItautoMC Require Import Form Lit Num NumInt Solver.

(* The solver on unary keys and on machine-integer keys. *)
Module NSolver := Make NatNum.
Module ISolver := Make IntNum.

(* a -> a, as node 1 of a table. *)
Definition t_id := [:: NAt 0; NImp [:: 0] 0].

Goal NSolver.solve t_id 1 = Valid [::]. Proof. by vm_compute. Qed.
Goal ISolver.solve t_id 1 = Valid [::]. Proof. by vm_compute. Qed.

(* a node outside the table is not proved. *)
Goal ISolver.solve t_id 2 = OutOfFuel. Proof. by vm_compute. Qed.

(* Closed under the global context. *)
Print Assumptions NSolver.solve_sound.

(* The axioms of the primitive integers only. *)
Print Assumptions ISolver.solve_sound.
