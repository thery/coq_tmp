(* The solver: clausal form, unit propagation, case split, implication
   clauses, and its soundness.  After Besson's itauto
   (theories/Formula.v cnf, unit_propagation, case_split, prover_arrows,
   prover), without backjumping, watched literals or Patricia trees. *)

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
   Formula.v cnf_plus_and .. cnf_minus_impl).  [Pos i]: how to use i; [Neg i]:
   how to prove i.  [classic]: the goal is False. *)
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
Definition unit := (lit * seq lit)%type.

(* Literal l is among the units. *)
Definition assigned (U : seq unit) (l : lit) := has (fun u => u.1 == l) U.

(* The dependencies of the unit of literal l. *)
Definition dep (U : seq unit) (l : lit) := (nth (l, [::]) U (find (fun u => u.1 == l) U)).2.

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

(* A clause one can split on: open, and either the goal is False or its
   negative literals are decidable (itauto, Formula.v find_split). *)
Definition splittable (classic : bool) U c :=
  ~~ satisfied U c && (1 < size (undecided U c)) &&
  (classic || all (fun l => if l is Neg i then dfl i else true) (undecided U c)).

(* The clause to split on, reduced by the units, with its dependencies. *)
Definition find_split (classic : bool) U (cs : seq (seq lit)) :=
  let k := find (splittable classic U) cs in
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

(* The introduction rule for node i: its premises become units; its
   conclusion becomes the goal, or, when decidable, a negative unit with
   the goal False (itauto, Formula.v intro_impl). *)
Definition intro_lits (i : nat) : seq lit * option nat :=
  let: (l, r) := if node_of i is NImp l r then (l, r) else ([::], i) in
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
Fixpoint prove n (arr : seq nat) (U : seq unit) (g : option nat) : result :=
  if n is n'.+1 then
    if closed U g is Some d then Valid d else
    match find_unit U cs with
    | Some (None, d) => Valid d
    | Some (Some l, d) => prove n' arr ((l, d) :: U) g
    | None =>
      match find_split (g == None) U cs with
      | Some (c, d) => try_branches (fun l => prove n' arr ((l, [:: l]) :: U) g) c d
      | None =>
        let sub i :=
          let: (hs, g') := intro_lits i in
          if prove n' (rem i arr) ([seq (h, [:: h]) | h <- hs] ++ U) g' is Valid d
          then Some [seq k <- d | k \notin hs] else None in
        try_arrows sub (fun i d => prove n' arr ((Pos i, d) :: U) g)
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
(* Soundness *)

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

(* Meanings of a literal, a clause, a set of literals, units, a goal. *)
Definition lsem l := match l with Pos i => p i | Neg i => ~ p i end.

Fixpoint csem (c : seq lit) : Prop :=
  match c with
  | [::] => False
  | Pos i :: c' => p i \/ csem c'
  | Neg i :: c' => p i -> csem c'
  end.

Definition dsem (d : seq lit) := forall l, l \in d -> lsem l.

(* Each unit holds when its dependencies hold. *)
Definition usem (U : seq unit) := forall u, u \in U -> dsem u.2 -> lsem u.1.

Definition gsem (g : option nat) := if g is Some i then p i else False.

(* A literal and its negation cannot both hold. *)
Lemma lsem_neg l : lsem l -> lsem (neg l) -> False.
Proof. by case: l => i /=; [move=> pi /(_ pi) | move=> npi /npi]. Qed.

(* A literal depending on itself is a valid unit. *)
Lemma usem_self l U : usem U -> usem ((l, [:: l]) :: U).
Proof. by move=> uU u; rewrite inE => /orP[/eqP->/= /(_ l (mem_head _ _))|/uU]. Qed.

(* Units are kept by adding one that holds under its dependencies. *)
Lemma usem_cons l d U : (dsem d -> lsem l) -> usem U -> usem ((l, d) :: U).
Proof. by move=> ll uU u; rewrite inE => /orP[/eqP->//|/uU]. Qed.

(* A set of literals holds when its two parts hold. *)
Lemma dsem_cat d1 d2 : dsem (d1 ++ d2) <-> dsem d1 /\ dsem d2.
Proof.
split=> [H|[H1 H2] l]; last by rewrite mem_cat => /orP[/H1|/H2].
by split=> l ld; apply: H; rewrite mem_cat ld ?orbT.
Qed.

(* An assigned literal holds under its dependencies. *)
Lemma dep_sound U l : usem U -> assigned U l -> dsem (dep U l) -> lsem l.
Proof.
move=> uU al; rewrite /dep; set u := nth _ _ _.
have uU' : u \in U by apply/mem_nth; rewrite -has_find.
have /eqP <- := nth_find (l, [::]) al.
exact: uU.
Qed.

Lemma csem_negs l c :
  csem (map Neg l ++ c) <-> ((forall j, j \in l -> p j) -> csem c).
Proof.
elim: l => [|i l IH] /=; first by split=> [H _|H]; [|apply: H].
split=> [H H1|H pi].
  have /IH := H (H1 i (mem_head _ _)); apply=> k kl; apply: H1; by rewrite inE kl orbT.
apply/IH => H1; apply: H => k; rewrite inE => /orP[/eqP->//|]; exact: H1.
Qed.

(* A clause of positive literals: one of them holds. *)
Lemma csem_poss l : csem (map Pos l) <-> exists2 j, j \in l & p j.
Proof.
elim: l => [|i l IH] /=; first by split=> // [[]].
split=> [[pi|/IH[k kl pk]]|[k]].
- by exists i; rewrite ?mem_head.
- by exists k; rewrite // inE kl orbT.
by rewrite inE => /orP[/eqP-> pi|kl pk]; [left|right; apply/IH; exists k].
Qed.

(* A clause with one literal means the literal. *)
(* A clause with one literal means the literal. *)
Lemma csem1 l : csem [:: l] -> lsem l.
Proof. by case: l => i /= => [[]|]. Qed.

(* The refuted literals of a clause can be dropped. *)
Lemma csem_undecided U c : (forall l, l \in c -> assigned U (neg l) -> lsem (neg l)) ->
  csem c -> csem (undecided U c).
Proof.
elim: c => [//|l c IH] /= H.
have {}IH : csem c -> csem (undecided U c).
  by apply: IH => k kc; apply: H; rewrite inE kc orbT.
case: ifP => [_ | /negbFE /(H l (mem_head _ _))]; case: l {H} => i /=.
- by case=> [pi|/IH]; [left|right].
- by move=> H /H /IH.
- by move=> npi [/npi|/IH].
- by move=> pi /(_ pi) /IH.
Qed.

(* The dependencies of the refuting units give the refutations. *)
Lemma cdeps_sound U c : usem U -> dsem (cdeps U c) ->
  forall l, l \in c -> assigned U (neg l) -> lsem (neg l).
Proof.
move=> uU dc l lc al; apply: dep_sound (al) _ => // k kd; apply: dc.
rewrite mem_undup; apply/flattenP; exists (dep U (neg l)) => //.
by apply/mapP; exists l; rewrite // mem_filter al lc.
Qed.

(* A unit or a conflict found by [find_unit] holds under its dependencies. *)
Lemma find_unit_sound U cs o d : find_unit U cs = Some (o, d) -> usem U ->
  (forall c, c \in cs -> csem c) -> dsem d -> if o is Some l then lsem l else False.
Proof.
move=> + uU; elim: cs => [//|c cs IH] /= + csP.
have csP' k : k \in cs -> csem k by move=> kc; apply: csP; rewrite inE kc orbT.
case: ifP => [_ /IH|_]; first exact.
case E: (undecided U c) => [|l [|l' c']]; last by move=> /IH; apply.
all: move=> [<- <-] dd; have := csem_undecided (cdeps_sound uU dd) (csP c (mem_head _ _)).
  by rewrite E.
by rewrite E => /csem1.
Qed.

(* A conflict found by [conflict] refutes its dependencies. *)
Lemma conflict_sound U d : conflict U = Some d -> usem U -> dsem d -> False.
Proof.
rewrite /conflict; case: ifP => // ltk [<-] uU.
move: (nth_find (Pos 0, [::]) (etrans (has_find _ _) ltk)) (mem_nth (Pos 0, [::]) ltk).
move: (nth _ _ _) => u an uin /dsem_cat[d1 d2].
have al : assigned U u.1 by apply/hasP; exists u.
exact: lsem_neg (dep_sound uU al d1) (dep_sound uU an d2).
Qed.

(* [closed] gives a proof of the goal under its dependencies. *)
Lemma closed_sound U g d : closed U g = Some d -> usem U -> dsem d -> gsem g.
Proof.
rewrite /closed; case: g => [i|] /=; last by move=> /conflict_sound H /H H1 /H1.
case: ifP => [ai [<-] uU|_ /conflict_sound H /H H1 /H1 //]; exact: dep_sound.
Qed.

(* Excluded middle for a goal False or a decidable proposition. *)
Lemma em_goal g P : g = None \/ decidable P -> (P \/ ~ P -> gsem g) -> gsem g.
Proof.
case=> [->|dP] H; last exact: H.
by apply: (H); right=> pP; apply: H; left.
Qed.

(* The clause given by [find_split] holds under its dependencies, and it
   may be split. *)
Lemma find_split_sound cl U cs c d : find_split t cl U cs = Some (c, d) -> usem U ->
  (forall k, k \in cs -> csem k) ->
  (dsem d -> csem c) /\ (forall i, Neg i \in c -> cl \/ dfl t i).
Proof.
rewrite /find_split; case: ifP => // ltk [<- <-] uU csP.
split=> [dd|]; first by apply/(csem_undecided (cdeps_sound uU dd))/csP/mem_nth.
have /(nth_find [::]) /andP[_] : has (splittable t cl U) cs by rewrite has_find.
case/orP => [-> i _|/allP H i ic]; first by left.
by right; apply: H ic.
Qed.

(* A successful case split proves the goal under its dependencies: each
   branch proves it, or one branch proves it without its literal. *)
Lemma try_branches_sound g pr c acc d :
  (forall l dl, l \in c -> pr l = Valid dl -> dsem dl -> gsem g) ->
  (forall i, Neg i \in c -> g = None \/ decidable (p i)) ->
  (dsem acc -> (csem c -> gsem g) -> gsem g) ->
  try_branches pr c acc = Valid d -> dsem d -> gsem g.
Proof.
elim: c acc => [acc _ _ H /= [<-] da|l c IH acc Hb Hd H /=]; first by apply: H.
have Hb' k dk : k \in c -> pr k = Valid dk -> dsem dk -> gsem g.
  by move=> kc; apply: Hb; rewrite inE kc orbT.
have Hd' i : Neg i \in c -> g = None \/ decidable (p i).
  by move=> ic; apply: Hd; rewrite inE ic orbT.
case E: (pr l) => [dl| |] //; case: ifP => [ld|_ [<-]]; last exact: Hb (mem_head _ _) E.
apply: IH Hb' Hd' _ => /dsem_cat[dl' da] K.
have lgo : lsem l -> gsem g.
  move=> ll; apply: Hb (mem_head _ _) E _ => k kd.
  by have [/eqP->//|nkl] := boolP (k == l); apply: dl'; rewrite mem_filter nkl.
apply: H da _; case: l {E ld Hb dl'} Hd lgo => i Hd lgo /=.
  by case=> [pi|/K]; [apply: lgo|].
move=> H; apply: em_goal (Hd i (mem_head _ _)) _ => -[/H /K //|npi]; exact: lgo.
Qed.

(* A successful [try_arrows] proved one implication and went on. *)
Lemma try_arrowsP sub cont stuck U a d : (forall d', stuck <> Valid d') ->
  try_arrows sub cont stuck U a = Valid d ->
  exists i d', sub i = Some d' /\ cont i d' = Valid d.
Proof.
move=> nstuck; elim: a => [/nstuck//|i a IH] /=; case: ifP => _; first exact: IH.
by case E: (sub i) => [d'|] H; [exists i, d' | apply: IH].
Qed.

(* The introduction rule: its units and goal prove node i. *)
Lemma intro_sound i :
  (let: (hs, g') := intro_lits t i in dsem hs -> gsem g') -> p i.
Proof.
rewrite /intro_lits.
have [l [r [-> pi]]] : exists l r,
    (if node_of t i is NImp l r then (l, r) else ([::], i)) = (l, r) /\
    (p i <-> ((forall j, j \in l -> p j) -> p r)).
  case E: (node_of t i) => [|a|a|l|l|l r];
    try by exists [::], i; split=> //; split=> [pi _|]; [|apply].
  by exists l, r; split=> //; rewrite p_node E; apply: impsP.
move=> H; apply/pi => pl; have ul : dsem (map Pos l) by move=> k /mapP[j jl ->]; apply: pl.
move: H; case: ifP => [/dflP dr H|_ H]; last exact: H.
case: dr => // npr; exfalso; apply: H.
by apply/dsem_cat; split=> // k; rewrite inE => /eqP->.
Qed.

(* ------------------------------------------------------------------ *)
(* Soundness of the clausal form *)

Section Clausify.

(* The goal after the introduction rule; [classic] says it is False. *)
Variable g0 : option nat.

(* A clause may be assumed when proving the goal. *)
Definition okc c := (csem c -> gsem g0) -> gsem g0.

Lemma okc_valid c : csem c -> okc c.
Proof. by move=> cc; apply. Qed.

(* Clauses that may each be assumed may be assumed together. *)
Lemma okc_all (cs : seq (seq lit)) : (forall c, c \in cs -> okc c) ->
  ((forall c, c \in cs -> csem c) -> gsem g0) -> gsem g0.
Proof.
elim: cs => [_ H|c cs IH oks H]; first by apply: H.
apply: (oks c (mem_head _ _)) => cc; apply: IH => [k kc|H1].
  by apply: oks; rewrite inE kc orbT.
by apply: H => k; rewrite inE => /orP[/eqP->//|/H1].
Qed.

(* The clauses given by [expand] may be assumed. *)
Lemma expand_sound (classic : bool) (l : lit) : (classic -> g0 = None) ->
  forall c, c \in (expand t classic l).1.1 -> okc c.
Proof.
move=> clP c; case: l => i /=; have := p_node i; rewrite /node_of.
  case: (nth NFF t i) => [|a|a|l|l|l r] //= pi.
  - by rewrite inE => /eqP-> ; apply: okc_valid; rewrite /= pi.
  - case/mapP=> j jl ->; apply: okc_valid => /= ip; left.
    by move: ip; rewrite pi => /andsP; apply.
  - rewrite inE => /eqP->; apply: okc_valid => /= /[dup] ip; rewrite pi => /orsP[j jl pj].
    by apply/csem_poss; exists j.
  - rewrite inE => /eqP->; apply: okc_valid => /= ip; apply/csem_negs => H; left.
    by move: ip; rewrite pi => /impsP; apply.
case: (nth NFF t i) => [|a|a|l|l|l r] //= pi.
- rewrite inE => /eqP->; apply: okc_valid; apply/csem_negs => H; left.
  by rewrite pi; apply/andsP.
- case/mapP=> j jl ->; apply: okc_valid => /= pj; left.
  by rewrite pi; apply/orsP; exists j.
rewrite inE => /orP[/eqP->|]; first by apply: okc_valid => /= pr; left; rewrite pi; apply/impsP.
case/mapP=> j; rewrite mem_filter => /andP[fj jl] ->.
have dj : g0 = None \/ decidable (p j) by case/orP: fj => [/clP|/dflP]; [left|right].
move=> H; apply: em_goal dj _ => -[pj|npj]; apply: H; first by left.
by right; left; rewrite pi; apply/impsP => /(_ j jl).
Qed.

(* All the clauses given by [clausify] may be assumed. *)
Lemma clausify_sound (classic : bool) n (seen todo : seq lit) (cs : seq (seq lit)) (arr : seq nat) : (classic -> g0 = None) ->
  (forall c, c \in cs -> okc c) ->
  forall c, c \in (clausify t classic n seen todo cs arr).1 -> okc c.
Proof.
move=> clP; elim: n seen todo cs arr => [|n IH] seen [|l todo] cs arr //= csP.
case: ifP => _; first exact: IH.
case E: expand => [[cs' kids] isarr]; apply: IH => k.
rewrite mem_cat => /orP[kc|]; last exact: csP.
by apply: (expand_sound (l := l) clP); rewrite E.
Qed.

End Clausify.

(* ------------------------------------------------------------------ *)
(* Soundness of the search *)

Section Prove.

Variable cs : seq (seq lit).
Hypothesis csP : forall c, c \in cs -> csem c.

(* A successful search proves its goal from its units and dependencies. *)
Lemma prove_sound n arr U g d : prove t cs n arr U g = Valid d -> usem U -> dsem d -> gsem g.
Proof.
elim: n arr U g d => [//|n IH] arr U g d /=.
case Ec: closed => [dc|]; first by move=> [<-]; apply: closed_sound Ec.
move=> + uU; case Eu: find_unit => [[[l|] du]|] H.
- apply: IH H _; apply: usem_cons (uU) => ddu.
  exact: (find_unit_sound Eu uU csP ddu).
- by move: H => [<-] /(find_unit_sound Eu uU csP).
case Es: find_split H => [[c dc]|] H.
  have [cc cd] := find_split_sound Es uU csP.
  apply: try_branches_sound H => [l dl lc /IH|i /cd [/eqP|/dflP]|dd K]; last 3 first.
  - by left.
  - by right.
  - by apply/K/cc.
  by apply; apply: usem_self.
have [i [d' [Hs Hc]]] := try_arrowsP (@Stuck_Valid _) H.
apply: (IH) Hc _; apply: usem_cons (uU) => dd'; apply: intro_sound.
move: Hs; case E: intro_lits => [hs g'].
case Hp: prove => [ds| |] //= [Ed] dhs; apply: IH Hp _ _.
  move=> u; rewrite mem_cat => /orP[/mapP[h hh ->] _|/uU//]; exact: dhs.
move=> k kd; have [/dhs//|khs] := boolP (k \in hs).
by apply: dd'; rewrite -Ed mem_filter khs.
Qed.

End Prove.

End Sound.

(* Soundness: when [solve] proves node g of a table, its meaning holds. *)
Theorem solve_sound env benv t g : solve t g = Valid [::] -> nth False (sem env benv t) g.
Proof.
rewrite /solve; case: ifP => // wft.
have := @intro_sound env benv t wft g; case Ei: intro_lits => [hs g'].
set todo := _ ++ _; case Ec: clausify => [cs arr] H1 H2; apply: H1 => dhs.
apply: (okc_all (cs := cs)) => [c|csP].
  have := @clausify_sound env benv t wft g' (g' == None)
            (size todo + (csize t).*2) [::] todo [::] [::].
  by rewrite Ec; apply=> // /eqP.
apply: (prove_sound wft csP H2) => // u /mapP[h hh ->] _; exact: dhs.
Qed.
