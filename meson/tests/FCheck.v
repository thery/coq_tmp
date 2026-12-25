(* Tests of the first-order checker fcheck (MesonFCheck.v). *)
From mathcomp Require Import ssreflect ssrbool seq.
From Meson Require Import MesonFTerm MesonFCheck.

(* The drinker's paradox: exists y, forall x, P y -> P x.  The γ node ∃
   gets the constant c, the δ node ∀ the Skolem term sk(c); the literal
   P x is connected to a second instance of P y, with y := sk(c). *)
Definition drinker :=
  QEx (QAll (QImp (QAtom 0 [:: TVar 1]) (QAtom 0 [:: TVar 0]))).

(* The table: the constant c (entry 0), the Skolem term of the δ node at
   [:: false] below the value c of the γ node (entry 1), and below the
   value sk(c) in the second instance (entry 2). *)
Definition objs :=
  [:: OApp 0 [::]; OSk [:: false] [:: GObj 0]; OSk [:: false] [:: GObj 1]].

Definition drinker_cert := (objs,
  FGamma (GObj 0) (FDelta (FAlpha true
    (FConn [:: false; false; false] [:: ([::], GObj 1)] FDone)))).

Definition c := GObj 0.

Example drinker_ok : fcheck drinker [::] drinker_cert.
Proof. by vm_compute. Qed.

Lemma drinker_holds (D : Type) (d0 : D) (P : D -> Prop) :
  exists y, forall x, P y -> P x.
Proof.
exact: (fcheck_sound drinker_ok d0 (fun _ _ => d0) (fun _ ds => P (head d0 ds))).
Qed.

(* The same proof with y := c in the second instance is rejected: the
   two atoms differ. *)
Example drinker_bad :
  fcheck drinker [::] (objs, FGamma c (FDelta (FAlpha true
    (FConn [:: false; false; false] [:: ([::], c)] FDone)))) = false.
Proof. by vm_compute. Qed.

Print Assumptions drinker_holds.

(* Certificates printed by nanocheck/tofcheck.elpi for the problems of
   nanocheck/gaps.elpi, which exercise the steps added for nano:
   - g6: nanoCoP's step into a one-clause matrix ((∃x. a x) is the first
     element of the start clause, the extension from l goes to l in that
     clause, whose path went into the matrix): the extension clause is
     the matrix alone ([isibs] stops at the beta node);
   - g7: the same step when the matrix is not a whole child of the beta
     node: [FBetaOne false] proves only the matrix, the other element of
     the child (m) is not proved;
   - g7b: a lemma ([FLem]): l in the hypothesis l -> a d is closed by the
     literal l of the start clause, proved before (o: the path prefers
     the second child of the start clause, where that l is). *)
Definition f_g6 := (QImp (QAnd (QOr (QAtom 0 [:: (TFun 0 [::])]) (QAtom 1 [::])) (QAnd (QImp (QAtom 1 [::]) (QAtom 0 [:: (TFun 1 [::])])) (QAll (QImp (QAtom 0 [:: (TVar 0)]) (QAtom 1 [::]))))) (QAnd (QEx (QAtom 0 [:: (TVar 0)])) (QAtom 1 [::]))).
Definition o_g6 : seq pos := [::].
Definition c_g6 : seq oent * fcert := ([:: (OApp 0 [::]); (OApp 1 [::])],
  (FAlpha true (FBeta (FGamma (GObj 0) (FConn [:: false; false; false] [::] (FNext (FConn [:: true; true] [::] (FNext (FGamma (GObj 1) (FConn [:: false; true; false; true] [::] (FNext (FConn [:: false; false; true] [::] FDone) FDone))) FDone)) FDone))) (FConn [:: false; false; true] [::] (FNext (FConn [:: false; true; true; false; false] [:: ([:: false; true; true], (GObj 0))] (FNext (FConn [:: true; true] [::] FDone) FDone)) FDone))))).
Example ok_g6 : fcheck f_g6 o_g6 c_g6.
Proof. by vm_compute. Qed.

Definition f_g7 := (QImp (QAnd (QOr (QAtom 0 [:: (TFun 0 [::])]) (QAtom 1 [::])) (QAnd (QImp (QAtom 1 [::]) (QAtom 0 [:: (TFun 1 [::])])) (QAnd (QAll (QImp (QAtom 0 [:: (TVar 0)]) (QAtom 1 [::]))) (QAnd (QAtom 2 [::]) (QAtom 3 [::]))))) (QAnd (QAnd (QEx (QAtom 0 [:: (TVar 0)])) (QAtom 2 [::])) (QAnd (QAtom 1 [::]) (QAtom 3 [::])))).
Definition o_g7 : seq pos := [::].
Definition c_g7 : seq oent * fcert := ([:: (OApp 0 [::]); (OApp 1 [::])],
  (FAlpha true (FBeta (FBeta (FGamma (GObj 0) (FConn [:: false; false; false] [::] (FNext (FConn [:: true; true; false] [::] (FNext (FBetaOne false (FGamma (GObj 1) (FConn [:: false; true; false; true] [::] (FNext (FConn [:: false; false; true] [::] FDone) FDone)))) FDone)) FDone))) (FConn [:: false; true; true; true; false] [::] FDone)) (FBeta (FConn [:: false; false; true] [::] (FNext (FConn [:: false; true; true; false; false; false] [:: ([:: false; true; true; false], (GObj 0))] (FNext (FConn [:: true; true; false] [::] FDone) FDone)) FDone)) (FConn [:: false; true; true; true; true] [::] FDone))))).
Example ok_g7 : fcheck f_g7 o_g7 c_g7.
Proof. by vm_compute. Qed.

Definition f_g7b := (QImp (QAnd (QOr (QAtom 0 [:: (TFun 0 [::])]) (QAtom 1 [::])) (QAnd (QImp (QAtom 1 [::]) (QAtom 0 [:: (TFun 1 [::])])) (QAnd (QAll (QImp (QAtom 0 [:: (TVar 0)]) (QAtom 1 [::]))) (QAtom 2 [::])))) (QAnd (QAnd (QEx (QAtom 0 [:: (TVar 0)])) (QAtom 2 [::])) (QAtom 1 [::]))).
Definition o_g7b : seq pos := [:: [:: true]].
Definition c_g7b : seq oent * fcert := ([:: (OApp 1 [::]); (OApp 0 [::])],
  (FAlpha true (FBeta (FBeta (FGamma (GObj 0) (FConn [:: false; true; false; true] [::] (FNext (FLem 1 1 [:: true; true]) FDone))) (FConn [:: false; true; true; true] [::] FDone)) (FConn [:: false; true; true; false; false; true] [:: ([:: false; true; true; false], (GObj 1))] (FNext (FConn [:: false; false; false] [::] (FNext (FConn [:: true; true] [::] FDone) FDone)) FDone))))).
Example ok_g7b : fcheck f_g7b o_g7b c_g7b.
Proof. by vm_compute. Qed.

(* Without [o] the lemma is rejected: the path would prefer the first
   child of the start clause, and nothing says that l is not realised. *)
Example g7b_no_order : fcheck f_g7b [::] c_g7b = false.
Proof. by vm_compute. Qed.

(* [FBetaOne] only where a literal of the path lies in that child: in the
   start clause of g7 the path is empty, so the matrix alone does not
   prove the child (∃x. a x) ∧ m, even with a correct proof of the
   matrix. *)
Definition c_g7_nocover :=
  let: (objs, t) := c_g7 in
  if t is FAlpha d (FBeta (FBeta tJ _) t1) then (objs, FAlpha d (FBeta (FBetaOne false tJ) t1))
  else c_g7.

Example g7_nocover : fcheck f_g7 o_g7 c_g7_nocover = false.
Proof. by vm_compute. Qed.
