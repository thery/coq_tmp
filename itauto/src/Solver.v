(* The solver and its soundness.  This file contains the algorithm
   (clausal form, unit propagation, case split with backjumping,
   implication clauses), after Besson's itauto (theories/Formula.v cnf,
   unit_propagation, case_split, prover_arrows, prover); the units are a
   map, and unit propagation follows occurrence lists (no watched
   literals: measured slower on the PH set, TRIED.md); then one
   specification lemma per step of the search, the graph [prove_spec]
   of the search, and the soundness theorem [solve_sound].

   The solver is a functor over the numbers and maps of Num.v: the nodes
   are named by keys during the search (one-step comparisons with the
   machine integers of NumInt.v), the table and its decidability flags
   are read from maps built once, and the result is given back on the
   node numbers. *)

From mathcomp Require Import boot.
From ItautoMC Require Import Form Lit Num.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Module Make (N : NUM).

Local Notation key := N.key.
Local Notation klit := (lit N.key).
Local Notation kresult := (result N.key).

(* ------------------------------------------------------------------ *)
(* Tables as maps *)

(* The map from the key of i to the entry i - i0 of xs, added to m. *)
Fixpoint tab_from T (i0 : nat) (xs : seq T) (m : N.map T) : N.map T :=
  if xs is x :: xs' then tab_from i0.+1 xs' (N.upd (N.key_of i0) (Some x) m) else m.

(* The map from the key of i to the entry i of xs. *)
Definition tab T (xs : seq T) := tab_from 0 xs (N.empty T).

(* The keys of a list of numbers. *)
Definition keys (l : seq nat) := map N.key_of l.

(* ------------------------------------------------------------------ *)
(* The algorithm *)

Section Algo.

(* The nodes of the table and their decidability flags, by key. *)
Variables (nm : N.map node) (dm : N.map bool).

Definition node_of k := odflt NFF (N.find k nm).
Definition dfl k := odflt false (N.find k dm).

(* The clauses given by a literal, the literals to clausify next, and
   whether the node is an implication kept for [try_arrows] (itauto,
   Formula.v cnf_plus_and .. cnf_minus_impl).  [Pos i]: how to use i;
   [Neg i]: how to prove i.  [classic]: the goal is False.  The children
   of a node are turned into keys here, once per literal. *)
Definition expand (classic : bool) (l : klit) : seq (seq klit) * seq klit * bool :=
  match l with
  | Pos i =>
    match node_of i with
    | NFF => ([:: [:: Neg i]], [::], false)
    | NAnd l => let l := keys l in ([seq [:: Neg i; Pos j] | j <- l], map Pos l, false)
    | NOr l => let l := keys l in ([:: Neg i :: map Pos l], map Pos l, false)
    | NImp l r =>
      let l := keys l in let r := N.key_of r in
      ([:: map Neg (i :: l) ++ [:: Pos r]], map Neg l ++ [:: Pos r], false)
    | _ => ([::], [::], false)
    end
  | Neg i =>
    match node_of i with
    | NAnd l => let l := keys l in ([:: map Neg l ++ [:: Pos i]], map Neg l, false)
    | NOr l => let l := keys l in ([seq [:: Neg j; Pos i] | j <- l], map Neg l, false)
    | NImp l r =>
      let l := keys l in let r := N.key_of r in
      let flat j := classic || dfl j in
      ([:: Neg r; Pos i] :: [seq [:: Pos j; Pos i] | j <- l & flat j],
       map Pos l ++ [:: Neg r], ~~ all flat l)
    | _ => ([::], [::], false)
    end
  end.

(* Clausal form of the literals [todo], each literal once ([seen]); also
   returns the implications kept aside. *)
Fixpoint clausify (classic : bool) n (seen todo : seq klit)
    (cs : seq (seq klit)) (arr : seq key) : seq (seq klit) * seq key :=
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
Definition ulit := (klit * seq klit)%type.

(* The units, by the key of their node (itauto keeps them in a map too). *)
Definition umap := N.map ulit.

(* Literal l is among the units. *)
Definition assigned (U : umap) (l : klit) :=
  if N.find (var l) U is Some u then u.1 == l else false.

(* The dependencies of the unit of literal l. *)
Definition dep (U : umap) (l : klit) := if N.find (var l) U is Some u then u.2 else [::].

(* Adding a unit: the new units, or, when the opposite literal is a unit,
   the dependencies of the clash. *)
Variant added := Added of umap | Clash of seq klit.

Definition add (l : klit) (d : seq klit) (U : umap) : added :=
  if N.find (var l) U is Some u then
    if u.1 == l then Added U else Clash (d ++ u.2)
  else Added (N.upd (var l) (Some (l, d)) U).

(* Add the unit l with dependencies d to U and go on with k; a clash
   proves the goal. *)
Definition push (l : klit) d U (k : umap -> kresult) : kresult :=
  match add l d U with Added U' => k U' | Clash d' => Valid d' end.

(* Add the units us one after the other, then go on with k. *)
Fixpoint push_all (us : seq ulit) U (k : umap -> kresult) : kresult :=
  if us is (l, d) :: us' then push l d U (fun U' => push_all us' U' k) else k U.

(* The literals of a clause not refuted by the units U. *)
Definition undecided U (c : seq klit) := [seq l <- c | ~~ assigned U (neg l)].

(* The dependencies of the units refuting literals of c. *)
Definition cdeps U (c : seq klit) :=
  undup (flatten [seq dep U (neg l) | l <- c & assigned U (neg l)]).

(* [has a s], computing [a] only up to the first success (the virtual
   machine computes both arguments of [||]). *)
Fixpoint lhas T (a : pred T) (s : seq T) :=
  if s is x :: s' then if a x then true else lhas a s' else false.

(* A clause with a literal among the units. *)
Definition satisfied U (c : seq klit) := lhas (assigned U) c.

(* One pass over clause c, one lookup per literal: None when a literal
   is among the units, else the literals not refuted ([undecided], when
   each unit is stored at the key of its literal, [reduce_undecided]). *)
Fixpoint reduce (U : umap) (c : seq klit) : option (seq klit) :=
  if c is l :: c' then
    if N.find (var l) U is Some u then if u.1 == l then None else reduce U c'
    else omap (cons l) (reduce U c')
  else Some [::].

(* The first clause refuted (None) or reduced to one literal (Some l) by
   the units U, with its dependencies. *)
Fixpoint find_unit U (cs : seq (seq klit)) : option (option klit * seq klit) :=
  if cs is c :: cs' then
    match reduce U c with
    | Some [::] => Some (None, cdeps U c)
    | Some [:: l] => Some (Some l, cdeps U c)
    | _ => find_unit U cs'
    end
  else None.

(* The clauses where each literal occurs: at key k, the clauses with
   [Pos k], then those with [Neg k]. *)
Definition occ := N.map (seq (seq klit) * seq (seq klit)).

(* The clauses of O where literal l occurs. *)
Definition occ_of (O : occ) (l : klit) :=
  if N.find (var l) O is Some p then if l is Pos _ then p.1 else p.2 else [::].

(* O with clause c added at literal l. *)
Definition occ_add (O : occ) (c : seq klit) (l : klit) : occ :=
  let p := odflt ([::], [::]) (N.find (var l) O) in
  N.upd (var l) (Some (if l is Pos _ then (c :: p.1, p.2) else (p.1, c :: p.2))) O.

(* The occurrences of the literals of the clauses cs. *)
Definition occs (cs : seq (seq klit)) : occ :=
  foldl (fun O c => foldl (fun O l => occ_add O c l) O c) (N.empty _) cs.

(* A literal whose node is decidable when it is a premise. *)
Definition dec_prem (l : klit) := if l is Neg i then dfl i else true.

(* A positive literal. *)
Definition is_pos (l : klit) := if l is Pos _ then true else false.

(* A positive literal on an atom. *)
Definition pos_atom (l : klit) :=
  if l is Pos i then if node_of i is (NAt _ | NB _) then true else false else false.

(* The clause to split on: an open clause with two literals left or more,
   whose negative literals are decidable unless the goal is False
   (classic); among them the first one with a positive literal on an
   atom, else the first one with a positive literal [pos], else the first
   one [first].  itauto (Formula.v find_split) looks first among the
   clauses watched on a positive literal, in the order of the keys of
   the literals, where the atoms come first; a split on an atom decides
   an atom of the goal, a split on a compound literal (such as [~ a] in
   [~ a \/ ~ b]) only one of its definitions, and on graph colouring
   written with [~ a \/ ~ b] the solver made 75 times more decisions
   (bench/gap/REPORT.md).  The clauses not satisfied are kept, in order,
   in [kept] then returned.  One pass, each test computed only when needed
   (the virtual machine computes both arguments of [&&] and [||]). *)
Fixpoint split_scan (classic : bool) U (cs kept : seq (seq klit))
    (pos first : option (seq klit * seq klit)) :=
  if cs is c :: cs' then
    if reduce U c is Some u then
      if (if 1 < size u then if classic then true else all dec_prem u else false) then
        if lhas pos_atom u then (Some (c, u), catrev kept cs)
        else split_scan classic U cs' (c :: kept)
          (if pos is None then if lhas is_pos u then Some (c, u) else None else pos)
          (if first is None then Some (c, u) else first)
      else split_scan classic U cs' (c :: kept) pos first
    else split_scan classic U cs' kept pos first
  else (if pos is None then first else pos, catrev kept [::]).

(* The clause to split on, reduced by the units, with its dependencies;
   and the clauses of cs not satisfied by the units (the only ones the
   branches need to look at for their splits). *)
Definition find_split (classic : bool) U (cs : seq (seq klit)) :=
  let: (sp, cs') := split_scan classic U cs [::] None None in
  (if sp is Some (c, u) then Some (u, cdeps U c) else None, cs').

(* The goal is among the units: the dependencies of the proof (two
   opposite units are seen when the second one is added, [add]). *)
Definition closed U (g : option key) : option (seq klit) :=
  if g is Some i then if assigned U (Pos i) then Some (dep U (Pos i)) else None
  else None.

(* The premises and the conclusion of node i (no premise when it is not
   an implication). *)
Definition premises i := if node_of i is NImp l r then (keys l, N.key_of r) else ([::], i).

(* The introduction rule for node i: its premises become units; its
   conclusion becomes the goal, or, when decidable, a negative unit with
   the goal False (itauto, Formula.v intro_impl). *)
Definition intro_lits (i : key) : seq klit * option key :=
  let: (l, r) := premises i in
  if dfl r then (map Pos l ++ [:: Neg r], None) else (map Pos l, Some r).

Definition is_atom i := if node_of i is (NAt _ | NB _) then true else false.

(* The literals of a stuck branch for a theory: the atoms of the units,
   negated, the unassigned atoms waiting as premises of open clauses,
   and the goal (itauto, Formula.v generate_conflict_clause): a theory
   clause is their disjunction. *)
Definition leaf (cs : seq (seq klit)) U (L : seq klit) (g : option key) : seq klit :=
  let opens := flatten [seq undecided U c | c <- cs & ~~ satisfied U c] in
  undup ([seq neg l | l <- L & is_atom (var l)] ++
         [seq Pos (var l) | l <- opens & if l is Neg i then is_atom i else false] ++
         (if g is Some i then if is_atom i then [:: Pos i] else [::] else [::])).

(* The branches of a case split, in order, collecting the dependencies
   in acc.  Backjumping (itauto, Formula.v case_split): a branch whose
   proof does not use its literal l proves the goal by itself, so the
   other branches are skipped. *)
Fixpoint try_branches (pr : klit -> kresult) (c acc : seq klit) : kresult :=
  if c is l :: c' then
    match pr l with
    | Valid d => if l \in d then try_branches pr c' ([seq k <- d | k != l] ++ acc) else Valid d
    | r => r
    end
  else Valid acc.

(* A sub-search for node i, with [pr] the search: the premises of i are
   units, its conclusion the goal; on success, the dependencies that are
   not premises of i. *)
Definition prove_arrow
    (pr : seq key -> umap -> seq klit -> seq klit -> bool -> seq (seq klit) -> option key -> kresult)
    (arr : seq key) U L S i : option (seq klit) :=
  let: (hs, g') := intro_lits i in
  if push_all [seq (h, [:: h]) | h <- hs] U (fun U' => pr (rem i arr) U' (hs ++ L) hs false S g') is Valid d
  then Some [seq k <- d | k \notin hs] else None.

(* The kept implications not yet proved, in order: [sub i] tries to prove
   i (its dependencies), [cont i d] goes on with i proved. *)
Fixpoint try_arrows (sub : key -> option (seq klit)) (cont : key -> seq klit -> kresult)
    (stuck : kresult) U (a : seq key) : kresult :=
  if a is i :: a' then
    if assigned U (Pos i) then try_arrows sub cont stuck U a' else
    if sub i is Some d then cont i d else try_arrows sub cont stuck U a'
  else stuck.

Section Prove.

(* The clauses, and where each literal occurs in them. *)
Variables (cs : seq (seq klit)) (O : occ).

(* The clauses to look at for a new unit: those where the opposite of the
   first pending unit occurs; when no unit is pending, all of them at the
   start of the search (full), for the clauses that are units from the
   start, and none afterwards (the occurrences found every other unit). *)
Definition cands (Q : seq klit) (full : bool) :=
  if Q is l :: _ then occ_of O (neg l) else if full then cs else [::].

(* The search: units U (their literals L, for [leaf]; the units Q whose
   consequences are pending; full at the start), clauses S to split on (a
   part of cs), goal g (None: False), kept implications arr. *)
Fixpoint prove n (arr : seq key) (U : umap) (L Q : seq klit) (full : bool)
    (S : seq (seq klit)) (g : option key) : kresult :=
  if n is n'.+1 then
    if closed U g is Some d then Valid d else
    match find_unit U (cands Q full) with
    | Some (None, d) => Valid d
    | Some (Some l, d) => push l d U (fun U' => prove n' arr U' (l :: L) (l :: Q) full S g)
    | None =>
      if Q is _ :: Q' then prove n' arr U L Q' full S g else
      let: (sp, S') := find_split (g == None) U S in
      match sp with
      | Some (c, d) =>
        try_branches (fun l => push l [:: l] U (fun U' => prove n' arr U' (l :: L) [:: l] false S' g)) c d
      | None =>
        try_arrows (prove_arrow (prove n') arr U L S')
          (fun i d => push (Pos i) d U (fun U' => prove n' arr U' (Pos i :: L) [:: Pos i] false S' g))
          (Stuck (leaf cs U L g)) U arr
      end
    end
  else OutOfFuel.

End Prove.

End Algo.

(* An upper bound of the literals [clausify] may meet. *)
Definition csize (t : seq node) := sumn [seq (size (children n)).+1 | n <- t].

(* The search on node g of a well-formed table t, small enough for its
   numbers to be keys: [Valid [::]] is a proof.  The fuel bounds the
   steps of one branch: each assigns or drops a unit, decides, or opens
   an implication, and a premise list may repeat a node (the same
   hypothesis twice), hence [csize t] rather than [size t]. *)
Definition solve_keys (t : seq node) (g : nat) : kresult :=
  if wf t && N.small (size t) && (g < size t) then
    let nm := tab t in let dm := tab (decs t) in
    let: (hs, g') := intro_lits nm dm (N.key_of g) in
    let todo := hs ++ (if g' is Some r then [:: Neg r] else [::]) in
    let: (cs, arr) := clausify nm dm (g' == None) (size todo + (csize t).*2) [::] todo [::] [::] in
    push_all [seq (h, [::]) | h <- hs] (N.empty ulit)
      (fun U => prove nm dm cs (occs cs) (4 * csize t).+1 arr U hs hs true cs g')
  else OutOfFuel.

(* The solver on node g of table t, with the result on node numbers. *)
Definition solve (t : seq node) (g : nat) : result nat := rmap N.nat_of (solve_keys t g).

(* ------------------------------------------------------------------ *)
(* Meanings *)

Section Tab.

Variables (T : Type) (d : T).

(* For a small number i, a key is the key of i iff its number is i. *)
Lemma eq_key_of k i : N.small i -> (k == N.key_of i) = (N.nat_of k == i).
Proof.
move=> si; apply/eqP/eqP => [->|<-]; first exact: N.key_ofK.
by rewrite N.nat_ofK.
Qed.

(* [tab_from i0 xs m] holds entry i - i0 of xs at the key of i, for i0 <= i
   < i0 + size xs, and agrees with m elsewhere. *)
Lemma find_tab_from i0 xs m k : N.small (i0 + size xs) ->
  N.find k (tab_from i0 xs m) =
  if i0 <= N.nat_of k < i0 + size xs then Some (nth d xs (N.nat_of k - i0)) else N.find k m.
Proof.
elim: xs i0 m => [|x xs IH] i0 m /=; first by rewrite addn0 ltnNge andbN.
rewrite addnS -addSn => sm.
have si0 : N.small i0 by apply: N.small_leq sm; rewrite addSn ltnW // ltnS leq_addr.
rewrite IH // N.find_upd eq_key_of //.
case: (ltngtP i0 (N.nat_of k)) => [lt|//|<-]; first by rewrite -(subnSK lt).
by rewrite subnn /= addSn ltnS leq_addr.
Qed.

(* [tab xs] holds entry i of xs at the key of i. *)
Lemma find_tab xs k : N.small (size xs) ->
  N.find k (tab xs) = if N.nat_of k < size xs then Some (nth d xs (N.nat_of k)) else None.
Proof. by move=> sm; rewrite /tab find_tab_from // N.find_empty subn0. Qed.

End Tab.

(* ------------------------------------------------------------------ *)
(* Occurrences *)

Section Occ.

Variable S : seq (seq klit).

(* All the clauses stored in O are in S. *)
Definition occ_in (O : occ) := forall k p, N.find k O = Some p -> {subset p.1 ++ p.2 <= S}.

(* The empty map stores no clause. *)
Lemma occ_in_empty : occ_in (N.empty _).
Proof. by move=> k p; rewrite N.find_empty. Qed.

(* The clauses where a literal occurs are in S. *)
Lemma occ_ofP O l : occ_in O -> {subset occ_of O l <= S}.
Proof.
rewrite /occ_of => OS c; case E: (N.find (var l) O) => [p|] //.
by have := OS _ _ E c; case: l {E} => i; rewrite mem_cat => + H; apply; rewrite H ?orbT.
Qed.

(* Adding a clause of S keeps the clauses in S. *)
Lemma occ_in_add O c l : occ_in O -> c \in S -> occ_in (occ_add O c l).
Proof.
move=> OS cS k q; rewrite /occ_add N.find_upd; case: eqP => [_ [<-] c'|_]; last exact: OS.
have : {subset (odflt ([::], [::]) (N.find (var l) O)).1
               ++ (odflt ([::], [::]) (N.find (var l) O)).2 <= S}.
  by case E: N.find => [p|] //; apply: OS E.
case: (odflt _ _) => p1 p2 /= pS; case: l => i /=.
  by rewrite inE => /predU1P[->//|/pS].
by rewrite mem_cat inE orbCA -mem_cat => /predU1P[->//|/pS].
Qed.

(* The occurrences of clauses of S are in S. *)
Lemma occs_in cs O : {subset cs <= S} -> occ_in O ->
  occ_in (foldl (fun O c => foldl (fun O l => occ_add O c l) O c) O cs).
Proof.
elim: cs O => [//|c cs IH] O sub OS /=.
apply: IH => [c' c'cs|]; first by apply: sub; rewrite inE c'cs orbT.
have cS : c \in S by apply: sub; rewrite mem_head.
by elim: {2}c O OS => [//|l ls IHl] O OS /=; apply: IHl; apply: occ_in_add.
Qed.

End Occ.

Section Sound.

Variables (env : seq Prop) (benv : seq bool) (t : seq node).
Hypothesis wft : wf t.
Hypothesis smt : N.small (size t).

Local Notation nm := (tab t).
Local Notation dm := (tab (decs t)).

(* The meaning of the node of key k. *)
Definition p k := nth False (sem env benv t) (N.nat_of k).

(* The node of key k is the entry of its number. *)
Lemma node_ofE k : node_of nm k = nth NFF t (N.nat_of k).
Proof.
rewrite /node_of (find_tab NFF) //; case: ltnP => //= le.
by rewrite nth_default.
Qed.

(* The meaning of the key of a node of the table is the meaning of the node. *)
Lemma p_key j : j < size t -> p (N.key_of j) = nth False (sem env benv t) j.
Proof. by move=> ltj; rewrite /p N.key_ofK //; apply: N.small_leq smt; apply: ltnW. Qed.

(* The meaning of node k is the meaning of its entry, on the keys of its children. *)
Lemma p_node k : p k = sem_node env benv (p \o N.key_of) (node_of nm k).
Proof.
rewrite node_ofE {1}/p sem_agree //; case: (ltnP (N.nat_of k) (size t)) => [lt|ge]; last first.
  by rewrite nth_default.
apply: sem_node_ext => j /(wf_children wft lt) ltj /=.
by rewrite p_key //; apply: ltn_trans lt.
Qed.

(* A node flagged decidable has a decidable meaning. *)
Lemma dflP k : dfl dm k -> decidable (p k).
Proof.
rewrite /dfl (find_tab false) ?size_tfold //; case: ifP => // _ /=.
exact: decsP.
Qed.

(* The meaning of a literal. *)
Definition lsem l := match l with Pos i => p i | Neg i => ~ p i end.

(* The meaning of a clause: [Neg i] reads "p i ->", [Pos i] reads "p i \/". *)
Fixpoint csem (c : seq klit) : Prop :=
  match c with
  | [::] => False
  | Pos i :: c' => p i \/ csem c'
  | Neg i :: c' => p i -> csem c'
  end.

(* A set of literals holds when each of them holds. *)
Definition dsem (d : seq klit) := {in d, forall l, lsem l}.

(* Each unit is stored at the key of its node and holds when its
   dependencies hold. *)
Definition usem (U : umap) :=
  forall k u, N.find k U = Some u -> var u.1 = k /\ (dsem u.2 -> lsem u.1).

(* The meaning of a goal ([None] is False). *)
Definition gsem (g : option key) := if g is Some i then p i else False.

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

(* Two different literals on the same node are opposite. *)
Lemma var_eq_neg (l l' : klit) : var l = var l' -> l != l' -> l = neg l'.
Proof. by case: l => i; case: l' => j /= ->; rewrite ?eqxx. Qed.

(* There is no unit at first. *)
Lemma usem_empty : usem (N.empty ulit).
Proof. by move=> k u; rewrite N.find_empty. Qed.

(* An assigned literal holds under its dependencies. *)
Lemma dep_sound U l : usem U -> assigned U l -> dsem (dep U l) -> lsem l.
Proof.
rewrite /assigned /dep => uU; case E: (N.find (var l) U) => [u|] // /eqP <-.
by case: (uU _ _ E).
Qed.

(* Adding a unit that holds under its dependencies to valid units, then
   going on with a sound continuation, is sound (a clash proves the goal). *)
Lemma push_sound g l d U k : usem U -> (dsem d -> lsem l) ->
  (forall U', usem U' -> proves g (k U')) -> proves g (push l d U k).
Proof.
move=> uU ld kP; rewrite /push /add; case E: (N.find (var l) U) => [u|].
  case: ifP => [_|ne]; first exact: kP.
  have [vu uP] := uU _ _ E; move=> /dsem_cat[dd du].
  by case: (lsem_neg (ld dd)); rewrite -(var_eq_neg vu (negbT ne)); apply: uP.
apply: kP => k' u'; rewrite N.find_upd; case: eqP => [-> [<-] //|_]; exact: uU.
Qed.

(* Adding units that hold under their dependencies is sound. *)
Lemma push_all_sound g us U k : usem U -> {in us, forall u, dsem u.2 -> lsem u.1} ->
  (forall U', usem U' -> proves g (k U')) -> proves g (push_all us U k).
Proof.
elim: us U => [|[l d] us IH] U uU /=; first by move=> _; apply.
by case/all_in_cons=> ld usP kP; apply: push_sound uU ld _ => U' uU'; apply: IH.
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

(* Under valid units, [reduce] gives the literals not refuted. *)
Lemma reduce_undecided U c u : usem U -> reduce U c = Some u -> u = undecided U c.
Proof.
move=> uU; elim: c u => [|l c IH] u /=; first by case=> <-.
have -> : assigned U (neg l) = if N.find (var l) U is Some v then v.1 == neg l else false.
  by case: l.
case E: N.find => [v|] /=; last by case: reduce IH => // r /(_ r erefl) -> [<-].
case: eqP => // /eqP vl /IH ->; have [vk _] := uU _ _ E.
by rewrite (var_eq_neg vk vl); case: (l) => i; rewrite /= eqxx.
Qed.

(* Under valid units, a valid clause holds reduced by [reduce]. *)
Lemma csem_reduce U c u : usem U -> reduce U c = Some u -> dsem (cdeps U c) -> csem c -> csem u.
Proof. by move=> uU /(reduce_undecided uU) ->; apply: csem_undecided. Qed.

(* [closed U g]: the units prove the goal under the returned
   dependencies. *)
Variant closed_spec U g : option (seq klit) -> Prop :=
  | Closed d of (usem U -> dsem d -> gsem g) : closed_spec U g (Some d)
  | Open : closed_spec U g None.

(* [closed U g] satisfies [closed_spec]. *)
Lemma closedP U g : closed_spec U g (closed U g).
Proof.
rewrite /closed; case: g => [i|]; last exact: Open.
case: ifP => [ai|_]; last exact: Open.
by apply: Closed => uU; apply: dep_sound.
Qed.

(* [find_unit U cs]: a new unit, or a conflict, that holds under the
   returned dependencies. *)
Variant find_unit_spec U : option (option klit * seq klit) -> Prop :=
  | FoundUnit l d of (usem U -> dsem d -> lsem l) : find_unit_spec U (Some (Some l, d))
  | FoundConflict d of (usem U -> dsem d -> False) : find_unit_spec U (Some (None, d))
  | NoUnit : find_unit_spec U None.

(* On valid clauses, [find_unit U cs] satisfies [find_unit_spec]. *)
Lemma find_unitP U cs : {in cs, forall c, csem c} -> find_unit_spec U (find_unit U cs).
Proof.
elim: cs => [|c cs IH] /=; first by move=> _; apply: NoUnit.
case/all_in_cons=> cc /IH {}IH.
case E: reduce => [[|l [|l' u]]|] //.
  by apply: FoundConflict => uU /(csem_reduce uU E)/(_ cc).
by apply: FoundUnit => uU /(csem_reduce uU E)/(_ cc)/csem1.
Qed.

(* [find_split cl U cs]: a clause that holds under the returned
   dependencies and may be split on: the goal is False ([cl]) or its
   premises are decidable. *)
Variant find_split_spec cl U : option (seq klit * seq klit) -> Prop :=
  | Split c d of (usem U -> dsem d -> csem c) & cl || all (dec_prem dm) c :
      find_split_spec cl U (Some (c, d))
  | NoSplit : find_split_spec cl U None.

(* The clause found by [split_scan] is [pos], [first], or a clause c of cs
   reduced to u, whose literals are decidable unless the goal is False. *)
Lemma split_scanP cl U cs kept pos first c u :
  (split_scan nm dm cl U cs kept pos first).1 = Some (c, u) ->
  [\/ Some (c, u) = pos, Some (c, u) = first |
      [/\ c \in cs, reduce U c = Some u & cl || all (dec_prem dm) u]].
Proof.
elim: cs kept pos first => [|c' cs IH] kept pos first /=.
  by case: pos => [p|] /= ->; [apply: Or31 | apply: Or32].
have sub P : [\/ Some (c, u) = pos, Some (c, u) = first | [/\ c \in cs, reduce U c = Some u & P]] ->
    [\/ Some (c, u) = pos, Some (c, u) = first | [/\ c \in c' :: cs, reduce U c = Some u & P]].
  by case=> [->|->|[cs_c ? ?]]; [apply: Or31 | apply: Or32 | apply: Or33; rewrite inE cs_c orbT].
case Ec: reduce => [u'|]; last by move/IH/sub.
case: ifP => [dec|_]; last by move/IH/sub.
have dec' : cl || all (dec_prem dm) u' by move: dec; case: ltnP => // _; case: cl.
case: ifP => _; first by case=> <- <-; apply: Or33; rewrite mem_head.
move/IH => {sub}.
have here : Some (c, u) = Some (c', u') ->
    [/\ c \in c' :: cs, reduce U c = Some u & cl || all (dec_prem dm) u].
  by case=> -> ->; rewrite mem_head.
case=> [|E|[cs_c ? ?]]; last by apply: Or33; rewrite inE cs_c orbT.
- case: pos => [p ->|]; first exact: Or31.
  by case: lhas => // /here; apply: Or33.
- by case: first E => [f ->|/here]; [apply: Or32 | apply: Or33].
Qed.

(* The clauses kept by [split_scan] are among cs and [kept]. *)
Lemma split_scan_sub cl U cs kept pos first :
  {subset (split_scan nm dm cl U cs kept pos first).2 <= kept ++ cs}.
Proof.
elim: cs kept pos first => [|c' cs IH] kept pos first /= c.
  by rewrite catrevE !cats0 mem_rev.
have sub1 : c \in kept ++ cs -> c \in kept ++ c' :: cs.
  by rewrite !mem_cat inE => /orP[->|->]; rewrite ?orbT.
have sub2 : c \in (c' :: kept) ++ cs -> c \in kept ++ c' :: cs.
  by rewrite mem_cat inE -orbA => /orP[/eqP->|]; rewrite mem_cat inE ?eqxx ?orbT // => /orP[]->; rewrite ?orbT.
case: reduce => [u|]; last by move/IH.
case: ifP => _; last by move/IH.
case: ifP => _; last by move/IH.
by rewrite /= catrevE !mem_cat mem_rev.
Qed.

(* On valid clauses, [find_split cl U cs] satisfies [find_split_spec]. *)
Lemma find_splitP cl U cs : {in cs, forall c, csem c} ->
  find_split_spec cl U (find_split nm dm cl U cs).1.
Proof.
move=> csP; rewrite /find_split.
have := @split_scanP cl U cs [::] None None.
case: split_scan => [[[c u]|] cs'] /= scP; last exact: NoSplit.
have [//|//|[cs_c Ec dec]] := scP c u erefl.
by apply: Split dec => uU dd; apply: csem_reduce uU Ec dd _; apply: csP.
Qed.

(* The clauses left by [find_split] are among cs. *)
Lemma find_split_sub cl U cs : {subset (find_split nm dm cl U cs).2 <= cs}.
Proof.
rewrite /find_split => c; have := @split_scan_sub cl U cs [::] None None c.
by case: split_scan.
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
  (forall l, proves g (pr l)) -> (g == None) || all (dec_prem dm) c ->
  (dsem acc -> assumable g c) -> proves g (try_branches pr c acc).
Proof.
elim: c acc => [|l c IH] acc prP dec cP /=; first by move=> /cP; apply.
have dec' : (g == None) || all (dec_prem dm) c.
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
Lemma premisesP i : p i <-> ({in (premises nm i).1, forall j, p j} -> p (premises nm i).2).
Proof.
rewrite /premises; case E: (node_of nm i) => [|a|a|l|l|l r] /=;
  try by split=> [pi _|]; last apply.
by rewrite (p_node i) E /= map_comp; apply: impsP.
Qed.

(* Node i holds when the units and the goal given by [intro_lits] prove it. *)
Lemma intro_sound i : (dsem (intro_lits nm dm i).1 -> gsem (intro_lits nm dm i).2) -> p i.
Proof.
rewrite /intro_lits; case: premises (premisesP i) => l r /= pi H.
apply/pi => pl; have dl : dsem (map Pos l) by move=> k /mapP[j jl ->]; apply: pl.
move: H; case: ifP => [/dflP dr|_] /= H; last exact: H.
have [//|npr] := dr; case: H; apply/dsem_cat; split=> // k.
by rewrite inE => /eqP->.
Qed.

(* A sub-search with a sound search [pr] proves its implication under
   the returned dependencies. *)
Lemma prove_arrow_sound pr arr U L S i d :
  (forall a V L' Q f h, usem V -> proves h (pr a V L' Q f S h)) ->
  prove_arrow nm dm pr arr U L S i = Some d -> usem U -> dsem d -> p i.
Proof.
move=> prP + uU dd; rewrite /prove_arrow => Ea; apply: intro_sound; move: Ea.
case: intro_lits => hs g' /= Ea dhs.
have hsP : {in [seq (h, [:: h]) | h <- hs], forall u, dsem u.2 -> lsem u.1}.
  by move=> u /mapP[h _ ->]; apply; rewrite mem_head.
move: Ea (push_all_sound uU hsP (fun U' uU' => prP (rem i arr) U' (hs ++ L) hs false g' uU')).
case: push_all => // ds [Ed]; apply=> k kd; have [/dhs//|khs] := boolP (k \in hs).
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
Lemma assumable_all g (cs : seq (seq klit)) : {in cs, forall c, assumable g c} ->
  ({in cs, forall c, csem c} -> gsem g) -> gsem g.
Proof.
elim: cs => [_ H|c cs IH /all_in_cons[cA csA] H]; first by apply: H.
by apply: cA => cc; apply: IH csA _ => csP; apply/H/all_in_cons.
Qed.

Section Clausify.

(* The goal after the introduction rule. *)
Variable g0 : option key.

(* The clauses given by [expand] may be assumed, when [classic] means
   that the goal is False. *)
Lemma expand_sound (classic : bool) l : (classic -> g0 = None) ->
  {in (expand nm dm classic l).1.1, forall c, assumable g0 c}.
Proof.
move=> clP c; case: l => i /=; have := p_node i.
  case: (node_of nm i) => [|a|a|l|l|l r] pi //; rewrite [sem_node _ _ _ _]/= in pi.
  - by rewrite inE => /eqP->; apply: assumable_valid; rewrite /= pi.
  - case/mapP=> j jl ->; apply: assumable_valid => /=; rewrite pi map_comp.
    by move=> /andsP/(_ j jl); left.
  - rewrite inE => /eqP->; apply: assumable_valid => /=; rewrite pi map_comp.
    by move=> /orsP/csem_poss.
  - rewrite inE => /eqP->; apply: assumable_valid => /=; rewrite csem_negs pi map_comp.
    by move=> /impsP H; apply/impsP => /H; left.
case: (node_of nm i) => [|a|a|l|l|l r] pi //; rewrite [sem_node _ _ _ _]/= map_comp in pi.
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
  {in (clausify nm dm classic n seen todo cs arr).1, forall c, assumable g0 c}.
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

Variables (cs : seq (seq klit)) (O : occ).
Hypothesis csP : {in cs, forall c, csem c}.
Hypothesis OP : occ_in cs O.

(* The clauses looked at for a new unit hold. *)
Lemma candsP Q f : {in cands cs O Q f, forall c, csem c}.
Proof. by case: Q => [|l Q] /= c; [case: f => //; apply: csP | move/(occ_ofP OP); apply: csP]. Qed.

(* The graph of [prove]: one constructor per branch of the code, with
   the facts given by the specification of that step; the recursive
   branches carry the graph of the search with one less fuel, for
   clauses to split on among cs. *)
Inductive prove_spec : nat -> seq key -> umap -> seq klit -> seq klit -> bool ->
    seq (seq klit) -> option key -> kresult -> Prop :=
  | ProveFuel arr U L Q f S g : prove_spec 0 arr U L Q f S g OutOfFuel
  | ProveClosed n arr U L Q f S g d of (usem U -> dsem d -> gsem g) :
      prove_spec n.+1 arr U L Q f S g (Valid d)
  | ProveConflict n arr U L Q f S g d of (usem U -> dsem d -> False) :
      prove_spec n.+1 arr U L Q f S g (Valid d)
  | ProveUnit n arr U L Q f S g l d of (usem U -> dsem d -> lsem l)
      & (forall a V L' Q' f' S' h, {subset S' <= cs} ->
           prove_spec n a V L' Q' f' S' h (prove nm dm cs O n a V L' Q' f' S' h)) :
      prove_spec n.+1 arr U L Q f S g
        (push l d U (fun U' => prove nm dm cs O n arr U' (l :: L) (l :: Q) f S g))
  | ProveDrop n arr U L l Q f S g of
      (forall a V L' Q' f' S' h, {subset S' <= cs} ->
         prove_spec n a V L' Q' f' S' h (prove nm dm cs O n a V L' Q' f' S' h)) :
      prove_spec n.+1 arr U L (l :: Q) f S g (prove nm dm cs O n arr U L Q f S g)
  | ProveSplit n arr U L f S g c d S' of (usem U -> dsem d -> csem c)
      & (g == None) || all (dec_prem dm) c & {subset S' <= cs}
      & (forall a V L' Q' f' S' h, {subset S' <= cs} ->
           prove_spec n a V L' Q' f' S' h (prove nm dm cs O n a V L' Q' f' S' h)) :
      prove_spec n.+1 arr U L [::] f S g
        (try_branches (fun l =>
           push l [:: l] U (fun U' => prove nm dm cs O n arr U' (l :: L) [:: l] false S' g)) c d)
  | ProveArrows n arr U L f S g S' of {subset S' <= cs}
      & (forall a V L' Q' f' S' h, {subset S' <= cs} ->
           prove_spec n a V L' Q' f' S' h (prove nm dm cs O n a V L' Q' f' S' h)) :
      prove_spec n.+1 arr U L [::] f S g
        (try_arrows (prove_arrow nm dm (prove nm dm cs O n) arr U L S')
           (fun i d => push (Pos i) d U
              (fun U' => prove nm dm cs O n arr U' (Pos i :: L) [:: Pos i] false S' g))
           (Stuck (leaf nm cs U L g)) U arr).

(* The search follows its graph. *)
Lemma proveP n arr U L Q f S g : {subset S <= cs} ->
  prove_spec n arr U L Q f S g (prove nm dm cs O n arr U L Q f S g).
Proof.
elim: n arr U L Q f S g => [|n IH] arr U L Q f S g Scs /=; first exact: ProveFuel.
case: closedP => [d cl|]; first exact: ProveClosed.
case: (find_unitP U (@candsP Q f)) => [l d ld|d cf|]; [exact: ProveUnit | exact: ProveConflict |].
case: Q => [|l Q]; last exact: ProveDrop.
have SP : {in S, forall c, csem c} by move=> c /Scs; apply: csP.
have := @find_split_sub (g == None) U S; have := @find_splitP (g == None) U S SP.
case: find_split => sp S' /= + S'S; have S'cs : {subset S' <= cs} by move=> c /S'S /Scs.
case=> [c d cd dec|]; [exact: ProveSplit | exact: ProveArrows].
Qed.

(* A search from valid units proves its goal from the returned literals. *)
Lemma prove_sound n arr U L Q f S g : {subset S <= cs} -> usem U ->
  proves g (prove nm dm cs O n arr U L Q f S g).
Proof.
move=> Scs; have PS := proveP n arr U L Q f g Scs; move: Scs.
elim: PS => {n arr U L Q f S g} //.
- by move=> n arr U L Q f S g d cf _ uU /(cf uU).
- move=> n arr U L Q f S g l d ld _ IH Scs uU; apply: (push_sound uU (ld uU)) => U' uU'.
  exact: (IH _ _ _ _ _ _ _ Scs Scs uU').
- by move=> n arr U L l Q f S g _ IH Scs; apply: (IH _ _ _ _ _ _ _ Scs Scs).
- move=> n arr U L f S g c d S' cd dec S'cs _ IH _ uU.
  apply: try_branches_sound dec _ => [l|dd]; last exact/assumable_valid/cd.
  by apply: (push_sound uU) => [|U' /(IH _ _ _ _ _ _ _ S'cs S'cs) //]; apply; rewrite mem_head.
move=> n arr U L f S g S' S'cs _ IH _ uU; apply: try_arrows_sound => // i d Ea.
apply: (push_sound uU) => [|U' /(IH _ _ _ _ _ _ _ S'cs S'cs) //].
by apply: prove_arrow_sound Ea uU => a V L' Q f' h; apply: (IH _ _ _ _ _ _ _ S'cs S'cs).
Qed.

End Prove.

End Sound.

(* Soundness: when [solve] proves node g of a table, its meaning holds. *)
Theorem solve_sound env benv t g : solve t g = Valid [::] -> nth False (sem env benv t) g.
Proof.
rewrite /solve /solve_keys; case: ifP => [/andP[/andP[wft smt] ltg]|_] //.
move=> Hp; rewrite -(p_key env benv smt ltg); apply: (intro_sound wft smt); move: Hp.
case: intro_lits => hs g'; set todo := _ ++ _.
case Ec: clausify (@clausify_sound env benv t wft smt g' (g' == None)
                    (size todo + (csize t).*2) [::] todo [::] [::]) => [cs arr] csA.
case Ep: push_all => [[|l d]| |] //= _ dhs.
apply: (assumable_all (cs := cs)) => [|csP]; first by apply: csA => // /eqP.
have hsP : {in [seq (h, [::]) | h <- hs], forall u, dsem env benv t u.2 -> lsem env benv t u.1}.
  by move=> u /mapP[h hh ->] _; apply: dhs.
have := push_all_sound (@usem_empty env benv t) hsP
  (fun U uU => prove_sound wft smt csP (occs_in (fun c (h : c \in cs) => h) (occ_in_empty cs)) (4 * csize t).+1 arr hs hs true g' (fun c (h : c \in cs) => h) uU).
by rewrite Ep; apply.
Qed.

End Make.
