(* Qed profile of mitauto (bench/qed.sh): two variants of the closing
   step, so that the parts of the Qed time can be told apart.
   mitauto1: the goal [itp_goal E BE T N F] closed by an axiom; Qed checks
             the rest (the table, the term that uses the marked goal,
             the proofs of the theory clauses and of the facts);
   mitauto2: closed by [solve_sound] with an axiom for
             [solve T N = Valid [::]]; Qed adds the conversion, in the
             virtual machine, of the meaning of node N with F;
   mitauto : the real tactic; Qed adds the run of the solver in the
             virtual machine. *)
From elpi Require Import elpi.
From mathcomp Require Import boot.
From ItautoMC Require Import Form Lit Solver Tactic.
From Ltac2 Require Import Ltac2.
Import ISolver.
Axiom prof_ax : forall P : Prop, P.
Axiom prof_eq : forall t n, solve t n = Valid [::].
Ltac2 close1 () := Control.enter (fun () =>
  lazy_match! goal with
  | [ |- itp_goal ?e ?be ?t ?n ?f ] => exact (prof_ax (itp_goal $e $be $t $n $f))
  end).
Ltac2 close2 () := Control.enter (fun () =>
  lazy_match! goal with
  | [ |- itp_goal ?e ?be ?t ?n _ ] =>
    Std.vm_cast_no_check (Constr.Unsafe.make (Constr.Unsafe.App '@solve_sound [| e; be; t; n; '(prof_eq $t $n) |]))
  end).
Set Default Proof Mode "Classic".
Tactic Notation "mitauto1" tactic(tac) := elpi mitauto run ltac_tactic:(intros; tac); ltac2:(close1 ()).
Tactic Notation "mitauto1" := mitauto1 fail.
Tactic Notation "mitauto2" tactic(tac) := elpi mitauto run ltac_tactic:(intros; tac); ltac2:(close2 ()).
Tactic Notation "mitauto2" := mitauto2 fail.
