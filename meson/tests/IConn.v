(* Phase B1 test: intuitionistic non-clausal connection proofs
   (MesonIConn.v), checked by [icheck].

   The certificates are found by a naive search in Gallina, not trusted:
   iterative deepening, and the value of each prefix variable taken from
   a small candidate set (strings of at most two prefix constants of the
   formula) instead of prefix unification. *)

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq fintype.
From Meson Require Import MesonCore MesonNC MesonIConn.

Fixpoint fpos (f : form) : seq pos :=
  [::] :: if f is (FAnd a b | FOr a b | FImp a b)
          then map (cons false) (fpos a) ++ map (cons true) (fpos b)
          else [::].

Definition lit_at n x := if kind_at n x is KLit p k then Some (p, k) else None.

(* The prefix symbols of the literal at [y]: [(false, c)] for the
   constant [c], [(true, q)] for the variable at [q]. *)
Definition syms n y : seq (bool * pos) :=
  [seq (if sub n q is Some (true, _) then true else false, q) |
     q <- [seq take i y | i <- iota 0 (size y).+1] &
     if sub n q is Some (_, FImp _ _) then size q < size y
     else if sub n q is Some (_, FAtom _) then true else false].

(* The substitutions that make the prefix [ss] equal to [g]. *)
Fixpoint solve (ss : seq (bool * pos)) (g : gstr) : seq subst :=
  match ss with
  | [::] => if g is [::] then [:: [::]] else [::]
  | (false, c) :: ss => if g is c' :: g then (if c == c' then solve ss g else [::]) else [::]
  | (true, q) :: ss =>
      flatten [seq [seq (q, take i g) :: s | s <- solve ss (drop i g)] | i <- iota 0 (size g).+1]
  end.

(* Candidate values: strings of at most one prefix constant. *)
Definition cands n :=
  let cs := [seq q <- fpos n.2 | if sub n q is Some (false, (FImp _ _ | FAtom _))
                                then true else false] in
  [::] :: [seq [:: c] | c <- cs].

Fixpoint search (fuel : nat) n (path : trie) (x : pos) (s : subst) :=
  if fuel is fuel.+1 then
    match kind_at n x with
    | KTrue => Some ITrue
    | KAlpha _ _ =>
        if search fuel n path (rcons x false) s is Some t then Some (IAlpha false t)
        else if search fuel n path (rcons x true) s is Some t then Some (IAlpha true t)
        else None
    | KBeta _ _ =>
        let fix try vs :=
          if vs is v :: vs then
            let s' := (x, v) :: s in
            if search fuel n path (rcons x false) s' is Some t0 then
              if search fuel n path (rcons x true) s' is Some t1 then Some (IBeta v t0 t1)
              else try vs
            else try vs
          else None in
        if sub n x is Some (true, FImp _ _) then try (cands n) else try [:: [::]]
    | KLit p k =>
        let fix all path xs :=
          if xs is (y, sy) :: xs then
            if search fuel n path y sy is Some t then
              if all path xs is Some ts then Some (INext t ts) else None
            else None
          else Some IDone in
        let fix conn sxs :=
          if sxs is (v, y, sy) :: sxs then
            let sx := (x, v) :: s in
            let path' := tlit n path sx [::] [::] x in
            if lpre n sx x == lpre n sy y then
              if all path' (isibs n path' sy [::] [::] y) is Some ts then Some (IConn v y sy ts)
              else conn sxs
            else conn sxs
          else None in
        let ok y := lit_at n y == Some (~~ p, k) in
        let vx := if p then cands n else [:: [::]] in
        let ys := [seq y <- fpos n.2 | ok y] in
        conn (flatten [seq [seq (v, y, sy) | y <- ys, sy <- solve (syms n y) (lpre n ((x, v) :: s) x)] | v <- vx])
    | _ => None
    end
  else None.

Fixpoint ids (k i : nat) f :=
  if k is k.+1 then
    if search i (false, f) TLeaf [::] [::] is Some t then Some t else ids k i.+1 f
  else None.

Definition isearch f := ids 12 1 f.

Definition A := FAtom 0.
Definition B := FAtom 1.
Definition C := FAtom 2.
Definition Neg a := FImp a FBot.
Definition Iff a b := FAnd (FImp a b) (FImp b a).

(* A certificate by hand: [A ⇒ A].  The prefix constant of the root is
   [[::]], the literal [A⁰] at [[:: true]] has the prefix
   [[::] [:: true]], the literal [A¹] at [[:: false]] the prefix
   [[::] V] with [V := [:: true]]. *)
Example id_by_hand :
  icheck (FImp A A)
    (IAlpha true (IConn [::] [:: false] [:: ([:: false], [:: [:: true]])] IDone)).
Proof. by []. Qed.

(* Intuitionistic theorems: a certificate is found and checked. *)
Definition ivalid := [::
  FImp (FImp A B) (FImp (FImp B C) (FImp A C));
  FImp (FAnd A B) (FAnd B A);
  FImp (FOr A B) (FOr B A);
  Neg (Neg (FOr A (Neg A)));
  Iff (FImp (FOr A B) C) (FAnd (FImp A C) (FImp B C));
  Iff (Neg (FOr A B)) (FAnd (Neg A) (Neg B));
  FImp (Neg (Neg (Neg A))) (Neg A);
  FImp (FImp (FImp (FImp A B) C) C) (FImp (FImp (FImp A B) C) (FImp (FImp A C) C))].

Example ivalid_checked :
  all (fun f => if isearch f is Some t then icheck f t else false) ivalid.
Proof. by vm_compute. Qed.

(* Classically valid only: the search finds no certificate (a sanity
   check; soundness is the theorem [icheck_sound]). *)
Definition cvalid := [::
  FOr A (Neg A);
  FImp (FImp (FImp A B) A) A;
  FImp (Neg (Neg A)) A;
  FOr (FImp A B) (FImp B A)].

Example cvalid_none : all (fun f => if isearch f is None then true else false) cvalid.
Proof. by vm_compute. Qed.

(* Non-vacuity of [icheck_sound]: the two-world model [false <= true],
   with every atom forced at [true] only, refutes excluded middle, so no
   certificate of it is accepted. *)
Lemma em_rejected t : ~~ icheck (FOr A (Neg A)) t.
Proof.
apply/negP => /icheck_sound H.
have Hr : reflexive (fun a b : bool => a ==> b) by case.
have Ht : transitive (fun a b : bool => a ==> b) by do 3!case.
have Hm : forall (k : nat) (w w' : bool), (w ==> w') -> w -> w' by move=> k [] [].
by have := H bool _ (fun _ (w : bool) => w) Hr Ht Hm false; move=> /orP[|/forallP/(_ true)].
Qed.

Print Assumptions icheck_sound.
Print Assumptions em_rejected.
