(* The solver and its soundness.  This file contains the algorithm
   (clausal form, unit propagation, case split with backjumping,
   implication clauses), after Besson's itauto (theories/Formula.v cnf,
   unit_propagation, case_split, prover_arrows, prover), without watched
   literals or Patricia trees; then one specification lemma per step of
   the search, the graph [prove_spec] of the search, and the soundness
   theorem [solve_sound]. *)

From mathcomp Require Import boot.
From ItautoMC Require Import Form Lit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* ------------------------------------------------------------------ *)
(* The algorithm *)

Section Algo.

Variable t : seq node.

Definition node_of i := nth NFF t i.
Definition dfl i := nth false (decs t) i.

(* The clauses given by a literal, the literals to clausify next, and
   whether the node is an implication kept for [try_arrows] (itauto,
   Formula.v cnf_plus_and .. cnf_minus_impl).  [Pos i]: how to use i;
   [Neg i]: how to prove i.  [classic]: the goal is False. *)
Definition expand (classic : bool) (l : lit) : seq (seq lit) * seq lit * bool :=
  match l with
  | Pos i =>
    match node_of i with
    | NFF => ([:: [:: Neg i]], [::], false)
    | NAnd l => ([seq [:: Neg i; Pos j] | j <- l], map Pos l, false)
    | NOr l => ([:: Neg i :: map Pos l], map Pos l, false)
    | NImp l r => ([:: map Neg (i :: l) ++ [:: Pos r]], map Neg l ++ [:: Pos r], false)
    | _ => ([::], [::], false)
    end
  | Neg i =>
    match node_of i with
    | NAnd l => ([:: map Neg l ++ [:: Pos i]], map Neg l, false)
    | NOr l => ([seq [:: Neg j; Pos i] | j <- l], map Neg l, false)
    | NImp l r =>
      let flat j := classic || dfl j in
      ([:: Neg r; Pos i] :: [seq [:: Pos j; Pos i] | j <- l & flat j],
       map Pos l ++ [:: Neg r], ~~ all flat l)
    | _ => ([::], [::], false)
    end
  end.

(* Clausal form of the literals [todo], each literal once ([seen]); also
   returns the implications kept aside. *)
Fixpoint clausify (classic : bool) n (seen todo : seq lit)
    (cs : seq (seq lit)) (arr : seq nat) : seq (seq lit) * seq nat :=
  if n is n'.+1 then
    if todo is l :: todo' then
      if l \in seen then clausify classic n' seen todo' cs arr else
      let: (cs', kids, isarr) := expand classic l in
      clausify classic n' (l :: seen) (kids ++ todo') (cs' ++ cs)
        (if isarr then var l :: arr else arr)
    else (cs, arr)
  else (cs, arr).

(* A unit: a literal with the decision literals it depends on (itauto,
   Formula.v Annot.t, field deps). *)
Definition ulit := (lit * seq lit)%type.

(* Literal l is among the units. *)
Definition assigned (U : seq ulit) (l : lit) := has (fun u => u.1 == l) U.

(* The dependencies of the unit of literal l. *)
Definition dep (U : seq ulit) (l : lit) := (nth (l, [::]) U (find (fun u => u.1 == l) U)).2.

(* The literals of a clause not refuted by the units U. *)
Definition undecided U (c : seq lit) := [seq l <- c | ~~ assigned U (neg l)].

(* The dependencies of the units refuting literals of c. *)
Definition cdeps U (c : seq lit) :=
  undup (flatten [seq dep U (neg l) | l <- c & assigned U (neg l)]).

(* A clause with a literal among the units. *)
Definition satisfied U (c : seq lit) := has (assigned U) c.

(* The first clause refuted (None) or reduced to one literal (Some l) by
   the units U, with its dependencies. *)
Fixpoint find_unit U (cs : seq (seq lit)) : option (option lit * seq lit) :=
  if cs is c :: cs' then
    if satisfied U c then find_unit U cs' else
    match undecided U c with
    | [::] => Some (None, cdeps U c)
    | [:: l] => Some (Some l, cdeps U c)
    | _ => find_unit U cs'
    end
  else None.

(* A literal whose node is decidable when it is a premise. *)
Definition dec_prem (l : lit) := if l is Neg i then dfl i else true.

(* A clause one can split on: open, and either the goal is False or its
   negative literals are decidable (itauto, Formula.v find_split). *)
Definition splittable (classic : bool) U c :=
  ~~ satisfied U c && (1 < size (undecided U c)) &&
  (classic || all dec_prem (undecided U c)).

(* A positive literal. *)
Definition is_pos (l : lit) := if l is Pos _ then true else false.

(* The index of the clause to split on: the first splittable clause with
   a positive literal left, else the first splittable clause (itauto,
   Formula.v find_split, looks first among the clauses watched on a
   positive literal). *)
Definition split_index (classic : bool) U (cs : seq (seq lit)) :=
  let k := find (fun c => splittable classic U c && has is_pos (undecided U c)) cs in
  if k < size cs then k else find (splittable classic U) cs.

(* The clause to split on, reduced by the units, with its dependencies. *)
Definition find_split (classic : bool) U (cs : seq (seq lit)) :=
  let k := split_index classic U cs in
  if k < size cs then let c := nth [::] cs k in Some (undecided U c, cdeps U c) else None.

(* Two units contradict each other: the dependencies of the conflict. *)
Definition conflict U : option (seq lit) :=
  let k := find (fun u => assigned U (neg u.1)) U in
  if k < size U then let l := (nth (Pos 0, [::]) U k).1 in Some (dep U l ++ dep U (neg l))
  else None.

(* The goal is among the units, or the units conflict: the dependencies
   of the proof. *)
Definition closed U (g : option nat) : option (seq lit) :=
  if g is Some i then
    if assigned U (Pos i) then Some (dep U (Pos i)) else conflict U
  else conflict U.

(* The premises and the conclusion of node i (no premise when it is not
   an implication). *)
Definition premises i := if node_of i is NImp l r then (l, r) else ([::], i).

(* The introduction rule for node i: its premises become units; its
   conclusion becomes the goal, or, when decidable, a negative unit with
   the goal False (itauto, Formula.v intro_impl). *)
Definition intro_lits (i : nat) : seq lit * option nat :=
  let: (l, r) := premises i in
  if dfl r then (map Pos l ++ [:: Neg r], None) else (map Pos l, Some r).

Definition is_atom i := if node_of i is (NAt _ | NB _) then true else false.

(* The literals of a stuck branch for a theory: the atoms of the units,
   negated, the unassigned atoms waiting as premises of open clauses,
   and the goal (itauto, Formula.v generate_conflict_clause): a theory
   clause is their disjunction. *)
Definition leaf (cs : seq (seq lit)) U (g : option nat) : seq lit :=
  let opens := flatten [seq undecided U c | c <- cs & ~~ satisfied U c] in
  undup ([seq neg u.1 | u <- U & is_atom (var u.1)] ++
         [seq Pos (var l) | l <- opens & if l is Neg i then is_atom i else false] ++
         (if g is Some i then if is_atom i then [:: Pos i] else [::] else [::])).

(* The branches of a case split, in order, collecting the dependencies
   in acc.  Backjumping (itauto, Formula.v case_split): a branch whose
   proof does not use its literal l proves the goal by itself, so the
   other branches are skipped. *)
Fixpoint try_branches (pr : lit -> result) (c acc : seq lit) : result :=
  if c is l :: c' then
    match pr l with
    | Valid d => if l \in d then try_branches pr c' ([seq k <- d | k != l] ++ acc) else Valid d
    | r => r
    end
  else Valid acc.

(* A sub-search for node i, with [pr] the search: the premises of i are
   units, its conclusion the goal; on success, the dependencies that are
   not premises of i. *)
Definition prove_arrow (pr : seq nat -> seq ulit -> option nat -> result)
    (arr : seq nat) U i : option (seq lit) :=
  let: (hs, g') := intro_lits i in
  if pr (rem i arr) ([seq (h, [:: h]) | h <- hs] ++ U) g' is Valid d
  then Some [seq k <- d | k \notin hs] else None.

(* The kept implications not yet proved, in order: [sub i] tries to prove
   i (its dependencies), [cont i d] goes on with i proved. *)
Fixpoint try_arrows (sub : nat -> option (seq lit)) (cont : nat -> seq lit -> result)
    (stuck : result) U (a : seq nat) : result :=
  if a is i :: a' then
    if assigned U (Pos i) then try_arrows sub cont stuck U a' else
    if sub i is Some d then cont i d else try_arrows sub cont stuck U a'
  else stuck.

Section Prove.

Variable cs : seq (seq lit).

(* The search: units U, goal g (None: False), kept implications arr. *)
Fixpoint prove n (arr : seq nat) (U : seq ulit) (g : option nat) : result :=
  if n is n'.+1 then
    if closed U g is Some d then Valid d else
    match find_unit U cs with
    | Some (None, d) => Valid d
    | Some (Some l, d) => prove n' arr ((l, d) :: U) g
    | None =>
      match find_split (g == None) U cs with
      | Some (c, d) => try_branches (fun l => prove n' arr ((l, [:: l]) :: U) g) c d
      | None =>
        try_arrows (prove_arrow (prove n') arr U) (fun i d => prove n' arr ((Pos i, d) :: U) g)
          (Stuck (leaf cs U g)) U arr
      end
    end
  else OutOfFuel.

End Prove.

(* An upper bound of the literals [clausify] may meet. *)
Definition csize := sumn [seq (size (children n)).+1 | n <- t].

End Algo.

(* The solver on node g of table t: [Valid [::]] is a proof. *)
Definition solve (t : seq node) (g : nat) : result :=
  if wf t then
    let: (hs, g') := intro_lits t g in
    let todo := hs ++ (if g' is Some r then [:: Neg r] else [::]) in
    let: (cs, arr) := clausify t (g' == None) (size todo + (csize t).*2) [::] todo [::] [::] in
    prove t cs (size t).*2.+1 arr [seq (h, [::]) | h <- hs] g'
  else OutOfFuel.

(* ------------------------------------------------------------------ *)
(* Meanings *)

Section Sound.

Variables (env : seq Prop) (benv : seq bool) (t : seq node).
Hypothesis wft : wf t.

Local Abbreviation p := (nth False (sem env benv t)).

(* The meaning of node i is the meaning of its entry. *)
Lemma p_node i : p i = sem_node env benv p (node_of t i).
Proof. exact: sem_agree. Qed.

(* A node flagged decidable has a decidable meaning. *)
Lemma dflP i : dfl t i -> decidable (p i).
Proof. exact: decsP. Qed.

(* The meaning of a literal. *)
Definition lsem l := match l with Pos i => p i | Neg i => ~ p i end.

(* The meaning of a clause: [Neg i] reads "p i ->", [Pos i] reads "p i \/". *)
Fixpoint csem (c : seq lit) : Prop :=
  match c with
  | [::] => False
  | Pos i :: c' => p i \/ csem c'
  | Neg i :: c' => p i -> csem c'
  end.

(* A set of literals holds when each of them holds. *)
Definition dsem (d : seq lit) := {in d, forall l, lsem l}.

(* Each unit holds when its dependencies hold. *)
Definition usem (U : seq ulit) := {in U, forall u, dsem u.2 -> lsem u.1}.

(* The meaning of a goal ([None] is False). *)
Definition gsem (g : option nat) := if g is Some i then p i else False.

(* A result [Valid d] proves the goal g from the literals d. *)
Definition proves g r := if r is Valid d then dsem d -> gsem g else True.

(* Clause c may be assumed when proving the goal g. *)
Definition assumable g c := (csem c -> gsem g) -> gsem g.

(* ------------------------------------------------------------------ *)
(* Literals, sets of literals, units *)

(* A literal and its negation cannot both hold. *)
Lemma lsem_neg l : lsem l -> lsem (neg l) -> False.
Proof. by case: l => i /=; [move=> pi /(_ pi) | move=> npi /npi]. Qed.

(* A concatenation of sets of literals holds iff both parts hold. *)
Lemma dsem_cat d1 d2 : dsem (d1 ++ d2) <-> dsem d1 /\ dsem d2.
Proof.
split=> [H|[H1 H2] l]; last by rewrite mem_cat => /orP[/H1|/H2].
by split=> l ld; apply: H; rewrite mem_cat ld ?orbT.
Qed.

(* Adding a unit that holds under its dependencies keeps the units valid. *)
Lemma usem_cons l d U : (dsem d -> lsem l) -> usem U -> usem ((l, d) :: U).
Proof. by move=> ld uU u; rewrite inE => /predU1P[->|/uU]. Qed.

(* A literal depending on itself is a valid unit. *)
Lemma usem_self l U : usem U -> usem ((l, [:: l]) :: U).
Proof. by apply: usem_cons; apply; rewrite mem_head. Qed.

(* Literals that hold, added to valid units with any dependencies, give valid units. *)
Lemma usem_lits (f : lit -> seq lit) hs U : dsem hs -> usem U ->
  usem ([seq (h, f h) | h <- hs] ++ U).
Proof. by move=> dhs uU u; rewrite mem_cat => /orP[/mapP[h hh ->] _|/uU//]; apply: dhs. Qed.

(* An assigned literal holds under its dependencies. *)
Lemma dep_sound U l : usem U -> assigned U l -> dsem (dep U l) -> lsem l.
Proof.
move=> uU al; rewrite /dep; set u := nth _ _ _.
have /eqP <- : u.1 == l := nth_find (l, [::]) al.
by apply/uU/mem_nth; rewrite -has_find.
Qed.

(* ------------------------------------------------------------------ *)
(* Clauses *)

(* A clause starting with negative literals is an implication. *)
Lemma csem_negs l c : csem (map Neg l ++ c) = imps (map p l) (csem c).
Proof. by elim: l => //= i l ->. Qed.

(* A clause of positive literals is the disjunction of its nodes. *)
Lemma csem_poss l : csem (map Pos l) <-> exists2 j, j \in l & p j.
Proof.
apply: iff_trans (orsP p l); elim: l => [|i l IH] //=.
apply: iff_trans (iff_sym (ors_cons _ _)); exact: or_iff_compat_l.
Qed.

(* A clause with one literal means the literal. *)
Lemma csem1 l : csem [:: l] -> lsem l.
Proof. by case: l => i /= => [[]|]. Qed.

(* A clause that holds still holds without the literals refuted by the
   units, under the dependencies of the refuting units. *)
Lemma csem_undecided U c : usem U -> dsem (cdeps U c) -> csem c -> csem (undecided U c).
Proof.
move=> uU dc; have refuted l : l \in c -> assigned U (neg l) -> lsem (neg l).
  move=> lc al; apply: dep_sound (al) _ => // k kd; apply: dc.
  rewrite mem_undup; apply/flattenP; exists (dep U (neg l)) => //.
  by apply/mapP; exists l; rewrite // mem_filter al lc.
elim: c refuted {dc} => [//|l c IH] /all_in_cons[ref /IH {}IH] /=.
case: ifP => [_ | /negbFE /ref]; case: l {ref} => i /=.
- by case=> [pi|/IH]; [left | right].
- by move=> H /H /IH.
- by move=> npi [/npi|/IH].
- by move=> pi /(_ pi) /IH.
Qed.

(* ------------------------------------------------------------------ *)
(* One specification per step of the search *)

(* [conflict U]: the units contradict each other under the returned
   dependencies. *)
Variant conflict_spec U : option (seq lit) -> Prop :=
  | Conflict d of (usem U -> dsem d -> False) : conflict_spec U (Some d)
  | NoConflict : conflict_spec U None.

(* [conflict U] satisfies [conflict_spec]. *)
Lemma conflictP U : conflict_spec U (conflict U).
Proof.
rewrite /conflict; case: ifP => [ltk|_]; last exact: NoConflict.
set u := nth _ U _; apply: Conflict => uU /dsem_cat[d1 d2].
have hasU : has (fun u => assigned U (neg u.1)) U by rewrite has_find.
have an : assigned U (neg u.1) := nth_find _ hasU.
have al : assigned U u.1 by apply/hasP; exists u; rewrite ?mem_nth.
exact: lsem_neg (dep_sound uU al d1) (dep_sound uU an d2).
Qed.

(* [closed U g]: the units prove the goal under the returned
   dependencies. *)
Variant closed_spec U g : option (seq lit) -> Prop :=
  | Closed d of (usem U -> dsem d -> gsem g) : closed_spec U g (Some d)
  | Open : closed_spec U g None.

(* [closed U g] satisfies [closed_spec]. *)
Lemma closedP U g : closed_spec U g (closed U g).
Proof.
have byconflict : closed_spec U g (conflict U).
  by case: conflictP => [d cf|]; [apply: Closed => uU /(cf uU) | apply: Open].
rewrite /closed; case: g byconflict => [i|//]; case: ifP => // ai _.
by apply: Closed => uU; apply: dep_sound.
Qed.

(* [find_unit U cs]: a new unit, or a conflict, that holds under the
   returned dependencies. *)
Variant find_unit_spec U : option (option lit * seq lit) -> Prop :=
  | FoundUnit l d of (usem U -> dsem d -> lsem l) : find_unit_spec U (Some (Some l, d))
  | FoundConflict d of (usem U -> dsem d -> False) : find_unit_spec U (Some (None, d))
  | NoUnit : find_unit_spec U None.

(* On valid clauses, [find_unit U cs] satisfies [find_unit_spec]. *)
Lemma find_unitP U cs : {in cs, forall c, csem c} -> find_unit_spec U (find_unit U cs).
Proof.
elim: cs => [|c cs IH] /=; first by move=> _; apply: NoUnit.
case/all_in_cons=> cc /IH {}IH; case: ifP => // _.
case E: undecided (csem_undecided (U := U) (c := c)) => [|l [|l' c']] reduce //.
  by apply: FoundConflict => uU /(reduce uU)/(_ cc).
by apply: FoundUnit => uU /(reduce uU)/(_ cc)/csem1.
Qed.

(* [find_split cl U cs]: a clause that holds under the returned
   dependencies and may be split on: the goal is False ([cl]) or its
   premises are decidable. *)
Variant find_split_spec cl U : option (seq lit * seq lit) -> Prop :=
  | Split c d of (usem U -> dsem d -> csem c) & cl || all (dec_prem t) c :
      find_split_spec cl U (Some (c, d))
  | NoSplit : find_split_spec cl U None.

(* The clause at [split_index], when there is one, is splittable. *)
Lemma split_indexP cl U cs : split_index t cl U cs < size cs ->
  splittable t cl U (nth [::] cs (split_index t cl U cs)).
Proof.
rewrite /split_index; case: ifP => [lt0 _|_ lt1].
  by have /andP[] := nth_find [::] (etrans (has_find _ _) lt0).
by apply: nth_find; rewrite has_find.
Qed.

(* On valid clauses, [find_split cl U cs] satisfies [find_split_spec]. *)
Lemma find_splitP cl U cs : {in cs, forall c, csem c} ->
  find_split_spec cl U (find_split t cl U cs).
Proof.
move=> csP; rewrite /find_split; case: ifP => [ltk|_]; last exact: NoSplit.
have /andP[_ dec] := split_indexP ltk.
apply: Split dec => uU dd; apply: csem_undecided uU dd _; exact/csP/mem_nth.
Qed.

(* Excluded middle on P, when the goal is False or P is decidable. *)
Lemma em_goal g P : (g == None) \/ decidable P -> (decidable P -> gsem g) -> gsem g.
Proof.
case=> [/eqP->|dP] H; last exact: H.
by apply: (H); right=> pP; apply: H; left.
Qed.

(* A case split proves the goal when every branch proves it, when the
   clause may be split, and when it may be assumed under acc. *)
Lemma try_branches_sound g pr c acc :
  (forall l, proves g (pr l)) -> (g == None) || all (dec_prem t) c ->
  (dsem acc -> assumable g c) -> proves g (try_branches pr c acc).
Proof.
elim: c acc => [|l c IH] acc prP dec cP /=; first by move=> /cP; apply.
have dec' : (g == None) || all (dec_prem t) c.
  by case/orP: dec => [->//|/andP[_ dc]]; apply/orP; right.
case: (pr l) (prP l) => [dl| |] //= lP; case: ifP => // ld.
apply: IH dec' _ => // /dsem_cat[dl' da] gc.
have lg : lsem l -> gsem g.
  move=> ll; apply: lP => k kd; have [->//|nkl] := eqVneq k l.
  by apply: dl'; rewrite mem_filter nkl.
apply: cP da _; case: l {ld lP dl'} dec lg => i dec lg /=.
  by case=> [/lg|/gc].
have em : (g == None) \/ decidable (p i).
  by case/orP: dec => [|/andP[/dflP]]; [left | right].
by move=> pic; apply: em_goal em _ => -[/pic/gc|/lg].
Qed.

(* The introduction rule: node i is its premises implying its conclusion. *)
Lemma premisesP i : p i <-> ({in (premises t i).1, forall j, p j} -> p (premises t i).2).
Proof.
rewrite /premises; case E: (node_of t i) => [|a|a|l|l|l r] /=;
  try by split=> [pi _|]; last apply.
by rewrite (p_node i) E; apply: impsP.
Qed.

(* Node i holds when the units and the goal given by [intro_lits] prove it. *)
Lemma intro_sound i : (dsem (intro_lits t i).1 -> gsem (intro_lits t i).2) -> p i.
Proof.
rewrite /intro_lits; case: premises (premisesP i) => l r /= pi H.
apply/pi => pl; have dl : dsem (map Pos l) by move=> k /mapP[j jl ->]; apply: pl.
move: H; case: ifP => [/dflP dr|_] /= H; last exact: H.
have [//|npr] := dr; case: H; apply/dsem_cat; split=> // k.
by rewrite inE => /eqP->.
Qed.

(* A sub-search with a sound search [pr] proves its implication under
   the returned dependencies. *)
Lemma prove_arrow_sound pr arr U i d :
  (forall a V h, usem V -> proves h (pr a V h)) ->
  prove_arrow t pr arr U i = Some d -> usem U -> dsem d -> p i.
Proof.
move=> prP + uU dd; rewrite /prove_arrow => Ea; apply: intro_sound; move: Ea.
case: intro_lits => hs g' /= Ea dhs.
move: Ea (prP (rem i arr) ([seq (h, [:: h]) | h <- hs] ++ U) g' (usem_lits dhs uU)).
case: (pr (rem i arr) _ g') => // ds [Ed]; apply=> k kd; have [/dhs//|khs] := boolP (k \in hs).
by apply: dd; rewrite -Ed mem_filter khs.
Qed.

(* The kept implications prove the goal when each continuation does,
   once its implication is proved. *)
Lemma try_arrows_sound g sub cont stuck U a : proves g stuck ->
  (forall i d, sub i = Some d -> proves g (cont i d)) ->
  proves g (try_arrows sub cont stuck U a).
Proof.
move=> stP contP; elim: a => [//|i a IH] /=.
by case: ifP => // _; case E: (sub i) => [d|] //; apply: contP.
Qed.

(* ------------------------------------------------------------------ *)
(* Soundness of the clausal form *)

(* A clause that holds may be assumed. *)
Lemma assumable_valid g c : csem c -> assumable g c.
Proof. by move=> cc; apply. Qed.

(* Clauses that may each be assumed may be assumed together. *)
Lemma assumable_all g (cs : seq (seq lit)) : {in cs, forall c, assumable g c} ->
  ({in cs, forall c, csem c} -> gsem g) -> gsem g.
Proof.
elim: cs => [_ H|c cs IH /all_in_cons[cA csA] H]; first by apply: H.
by apply: cA => cc; apply: IH csA _ => csP; apply/H/all_in_cons.
Qed.

Section Clausify.

(* The goal after the introduction rule. *)
Variable g0 : option nat.

(* The clauses given by [expand] may be assumed, when [classic] means
   that the goal is False. *)
Lemma expand_sound (classic : bool) l : (classic -> g0 = None) ->
  {in (expand t classic l).1.1, forall c, assumable g0 c}.
Proof.
move=> clP c; case: l => i /=; have := p_node i; rewrite /node_of.
  case: (nth NFF t i) => [|a|a|l|l|l r] //= pi.
  - by rewrite inE => /eqP->; apply: assumable_valid; rewrite /= pi.
  - case/mapP=> j jl ->; apply: assumable_valid => /=; rewrite pi.
    by move=> /andsP/(_ j jl); left.
  - rewrite inE => /eqP->; apply: assumable_valid => /=; rewrite pi.
    by move=> /orsP/csem_poss.
  - rewrite inE => /eqP->; apply: assumable_valid => /=; rewrite csem_negs pi.
    by move=> /impsP H; apply/impsP => /H; left.
case: (nth NFF t i) => [|a|a|l|l|l r] //= pi.
- rewrite inE => /eqP->; apply: assumable_valid; rewrite /= csem_negs.
  by apply/impsP => /andsP; rewrite -pi; left.
- case/mapP=> j jl ->; apply: assumable_valid => /= pj; left.
  by rewrite pi; apply/orsP; exists j.
rewrite inE => /predU1P[->|]; first by apply: assumable_valid => /= pr; left; rewrite pi; apply/impsP.
case/mapP=> j; rewrite mem_filter => /andP[fj jl] ->.
have em : (g0 == None) \/ decidable (p j).
  by case/orP: fj => [/clP->|/dflP]; [left | right].
move=> H; apply: em_goal em _ => -[pj|npj]; apply: H; first by left.
by right; left; rewrite pi; apply/impsP => /(_ j jl).
Qed.

(* All the clauses given by [clausify] may be assumed. *)
Lemma clausify_sound (classic : bool) n seen todo cs arr : (classic -> g0 = None) ->
  {in cs, forall c, assumable g0 c} ->
  {in (clausify t classic n seen todo cs arr).1, forall c, assumable g0 c}.
Proof.
move=> clP; elim: n seen todo cs arr => [|n IH] seen [|l todo] cs arr //= csA.
case: ifP => _; first exact: IH.
case E: expand (@expand_sound classic l clP) => [[cs' kids] isarr] /= expA.
by apply: IH => c; rewrite mem_cat => /orP[/expA|/csA].
Qed.

End Clausify.

(* ------------------------------------------------------------------ *)
(* Soundness of the search *)

Section Prove.

Variable cs : seq (seq lit).
Hypothesis csP : {in cs, forall c, csem c}.

(* The graph of [prove]: one constructor per branch of the code, with
   the facts given by the specification of that step; the recursive
   branches carry the graph of the search with one less fuel. *)
Inductive prove_spec : nat -> seq nat -> seq ulit -> option nat -> result -> Prop :=
  | ProveFuel arr U g : prove_spec 0 arr U g OutOfFuel
  | ProveClosed n arr U g d of (usem U -> dsem d -> gsem g) :
      prove_spec n.+1 arr U g (Valid d)
  | ProveConflict n arr U g d of (usem U -> dsem d -> False) :
      prove_spec n.+1 arr U g (Valid d)
  | ProveUnit n arr U g l d of (usem U -> dsem d -> lsem l)
      & (forall a V h, prove_spec n a V h (prove t cs n a V h)) :
      prove_spec n.+1 arr U g (prove t cs n arr ((l, d) :: U) g)
  | ProveSplit n arr U g c d of (usem U -> dsem d -> csem c)
      & (g == None) || all (dec_prem t) c
      & (forall a V h, prove_spec n a V h (prove t cs n a V h)) :
      prove_spec n.+1 arr U g
        (try_branches (fun l => prove t cs n arr ((l, [:: l]) :: U) g) c d)
  | ProveArrows n arr U g of (forall a V h, prove_spec n a V h (prove t cs n a V h)) :
      prove_spec n.+1 arr U g
        (try_arrows (prove_arrow t (prove t cs n) arr U)
           (fun i d => prove t cs n arr ((Pos i, d) :: U) g) (Stuck (leaf t cs U g)) U arr).

(* The search follows its graph. *)
Lemma proveP n arr U g : prove_spec n arr U g (prove t cs n arr U g).
Proof.
elim: n arr U g => [|n IH] arr U g /=; first exact: ProveFuel.
case: closedP => [d cl|]; first exact: ProveClosed.
case: (find_unitP U csP) => [l d ld|d cf|]; [exact: ProveUnit | exact: ProveConflict |].
case: (find_splitP (g == None) U csP) => [c d cd dec|]; first exact: ProveSplit.
exact: ProveArrows.
Qed.

(* A search from valid units proves its goal from the returned literals. *)
Lemma prove_sound n arr U g : usem U -> proves g (prove t cs n arr U g).
Proof.
elim: (proveP n arr U g) => {n arr U g} //.
- by move=> n arr U g d cf uU /(cf uU).
- by move=> n arr U g l d ld _ IH uU; apply: IH; apply: usem_cons (ld uU) uU.
- move=> n arr U g c d cd dec _ IH uU.
  apply: try_branches_sound dec _ => [l|dd]; first by apply: IH; apply: usem_self.
  exact/assumable_valid/cd.
move=> n arr U g _ IH uU; apply: try_arrows_sound => // i d Ea.
by apply: (IH); apply: usem_cons (uU); apply: prove_arrow_sound IH Ea uU.
Qed.

End Prove.

End Sound.

(* Soundness: when [solve] proves node g of a table, its meaning holds. *)
Theorem solve_sound env benv t g : solve t g = Valid [::] -> nth False (sem env benv t) g.
Proof.
rewrite /solve; case: ifP => // wft Hp; apply: (intro_sound (env := env) (benv := benv) wft).
move: Hp; case: intro_lits => hs g' /=; set todo := _ ++ _.
case Ec: clausify (@clausify_sound env benv t wft g' (g' == None)
                    (size todo + (csize t).*2) [::] todo [::] [::]) => [cs arr] csA Hp dhs.
have {}Hp : prove t cs (size t).*2.+1 arr [seq (h, [::]) | h <- hs] g' = Valid [::] := Hp.
apply: (assumable_all (cs := cs)) => [|csP]; first by apply: csA => // /eqP.
have u0 : usem env benv t [::] by [].
have := prove_sound wft csP (size t).*2.+1 arr g' (usem_lits (f := fun=> [::]) dhs u0).
by rewrite cats0 Hp; apply.
Qed.
