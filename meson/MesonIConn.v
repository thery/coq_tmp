(* Intuitionistic non-clausal connection proofs (propositional), checked
   by reflection, and their soundness for finite Kripke models (phase B1
   of SOUNDNESS-PLAN.md).

   The calculus is nanoCoP-i (Otten, "Non-clausal Connection-based
   Theorem Proving in Intuitionistic First-Order Logic", ARQNL 2016,
   Table 1 and Fig. 1), propositional, on the formula tree of MesonNC.v.
   Prefixes (Table 1): an implication with polarity 0 gives its children
   a prefix constant, one with polarity 1 a prefix variable; an atom adds
   its own constant (polarity 0) or variable (polarity 1).  A constant is
   named by its position (its Skolem arguments are not kept); ¬G is
   G ⇒ ⊥.

   A clause element is an instance: a position and a substitution [s]
   giving a ground prefix (a string of constants) to the prefix variables
   of the instance, by position.  Different instances of a position are
   the copies of nanoCoP-i: each has its own substitution.  The rules are
   those of MesonNC.v, with:
   - [IBeta t]: at an implication with polarity 1, [t] is the value of
     its prefix variable (ignored at the other beta nodes);
   - [IConn t y sy]: [t] is the value of the variable of the literal [x]
     (polarity 1), [(y, sy)] the instance connected to; the two ground
     prefixes must be equal (sigma-complementary connection, the
     substitution being ground: no prefix unification in the checker);
     a literal of the path covers a beta node of the walk to [y] when it
     lies in the direction of [y] and has the same ground prefix there.
   - lemmas (Otten's Lem): [IConnL] proves a literal without putting it
     on the path; the literal then gives the fact "its atom has the
     opposite value in the world of its prefix" to the elements after it,
     and [ILem] closes a literal by a fact.  A proof shared this way is
     checked once.  The certificate orders the proofs (the children of a
     beta node, [IBetaR]; the elements of an extension clause, [INth]) so
     that a reused literal comes before its uses, and a literal child of
     a beta node gives the other child the fact that it is not realised
     ([IBetaF], [IBetaS]).

   Soundness: in a finite Kripke model whose world [w0] does not force
   the formula, every constant [c] is read as a function from worlds to
   worlds (the witness world of the implication at [c] that is not
   forced, found by a finite search), so a ground prefix is a world above
   [w0].  At each beta node the path takes the first child that is
   realised (forced for polarity 1, not forced for polarity 0) in the
   world of its prefix (the second child first at the positions [rs] of
   [icheckp]); all the literals of the path are realised, and a
   connection would give a world that forces an atom and does not.  The
   facts hold in the model: the proof of an [IConnL] literal shows that
   the literal is not realised (it needs no path to it, only the facts
   and the path above), the child of a beta node that the path does not
   take is not realised, and a fact closes a literal of the opposite value
   in a world above (forced) or below (not forced).  No
   admissibility condition (occurs check) is used.

   Interface: the checkers [icheck] (used by IMesonConn.v) and [icheckp]
   (with the positions [rs], used by nanoi through IPCFmp.v) and their
   theorems [icheck_sound], [icheckp_sound] (finite Kripke models). *)

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq fintype.
From Meson Require Import MesonCore MesonNC.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Definition pos := seq bool.

(* A ground prefix: a string of prefix constants, named by position. *)
Definition gstr := seq pos.

(* A ground substitution: the values of prefix variables, by position. *)
Definition subst := seq (pos * gstr).

Definition look (s : subst) (q : pos) : gstr :=
  if [seq e <- s | e.1 == q] is e :: _ then e.2 else [::].

(* The path is kept as a trie of keys: for each literal of the path and
   each node above it, the position of the node and the ground prefix of
   the node in the instance of the literal.  A key is a string of
   [option bool]: the position, [None], then each constant of the ground
   prefix followed by [None].  Looking a key up costs its length, whatever
   the size of the path. *)
Definition key (q : pos) (g : gstr) : seq (option bool) :=
  map Some q ++ None :: flatten [seq rcons (map Some c) None | c <- g].

(* Cut at the first [None]: [a ++ None :: r = b ++ None :: r'], with no
   [None] in [a] and [b], gives [a = b] and [r = r']. *)
Lemma cat_none_inj (a b r r' : seq (option bool)) :
  None \notin a -> None \notin b -> a ++ None :: r = b ++ None :: r' -> a = b /\ r = r'.
Proof.
elim: a b => [|o a IH] [|o' b] //=.
- by move=> _ _ [->].
- by move=> _; rewrite inE => /norP[/eqP Ho _] [Ho' _]; case: Ho.
- by rewrite inE => /norP[/eqP Ho _] _ [Ho' _]; case: Ho.
rewrite !inE => /norP[_ Ha] /norP[_ Hb] [-> /(IH _ Ha Hb) [-> ->]].
by [].
Qed.

(* [map Some q] has no [None]. *)
Lemma none_map (q : pos) : None \notin map Some q.
Proof. by elim: q. Qed.

(* [key] is injective. *)
Lemma key_inj q g q' g' : key q g = key q' g' -> q = q' /\ g = g'.
Proof.
rewrite /key => /(cat_none_inj (none_map _) (none_map _)) [/(inj_map (@Some_inj _)) -> H].
split=> //; elim: g g' H => [|c g IH] [|c' g'] //=; rewrite -?cats1 -?catA /=.
- by case: c' => [|? ?].
- by case: c => [|? ?].
move=> /(cat_none_inj (none_map _) (none_map _)) [/(inj_map (@Some_inj _)) -> /IH ->].
by [].
Qed.

Inductive trie := TLeaf | TNode of bool & trie & trie & trie.

Definition tchild (t : trie) (o : option bool) :=
  if t is TNode _ tn tf tu then if o is Some b then if b then tu else tf else tn
  else TLeaf.

Fixpoint tmem (t : trie) (k : seq (option bool)) :=
  if k is o :: k then tmem (tchild t o) k else if t is TNode b _ _ _ then b else false.

Fixpoint tins (t : trie) (k : seq (option bool)) :=
  let: (b, tn, tf, tu) := if t is TNode b tn tf tu then (b, tn, tf, tu)
                          else (false, TLeaf, TLeaf, TLeaf) in
  match k with
  | [::] => TNode true tn tf tu
  | None :: k => TNode b (tins tn k) tf tu
  | Some false :: k => TNode b tn (tins tf k) tu
  | Some true :: k => TNode b tn tf (tins tu k)
  end.

(* The trie [tins t k] holds [k] and the keys of [t]. *)
Lemma tmem_ins t k k' : tmem (tins t k) k' = (k' == k) || tmem t k'.
Proof.
elim: k t k' => [|o k IH] t [|o' k'] /=.
- by case: t.
- by case: t => [|b tn tf tu]; case: o' => [[]|].
- by case: t => [|b tn tf tu]; case: o => [[]|].
case: t => [|b tn tf tu]; case: o => [[]|]; case: o' => [[]|] //=.
all: rewrite ?IH //=; by case: k' => [|? ?]; rewrite //= ?orbF; case: (tmem _ _) => //.
Qed.

Section Prefix.

Variable n : node.

(* The prefix symbol that the node at [q] gives to its children. *)
Definition seg (s : subst) (q : pos) : gstr :=
  match sub n q with
  | Some (false, FImp _ _) => [:: q]
  | Some (true, FImp _ _) => look s q
  | _ => [::]
  end.

(* The prefix symbol of the literal at [x]. *)
Definition own (s : subst) (x : pos) : gstr :=
  match sub n x with
  | Some (false, FAtom _) => [:: x]
  | Some (true, FAtom _) => look s x
  | _ => [::]
  end.

(* The ground prefix of the node at [pre ++ x], from [pre]. *)
Fixpoint gpw (s : subst) (pre x : pos) : gstr :=
  if x is d :: x then seg s pre ++ gpw s (rcons pre d) x else [::].

Definition gpre s x := gpw s [::] x.

(* The ground prefix of a literal. *)
Definition lpre s x := gpre s x ++ own s x.

(* The path as a trie: [tlit t s pre g x] adds to [t] the keys of the
   nodes from [pre] (excluded) down to [pre ++ x], in the instance [s];
   [g] is the ground prefix of [pre]. *)
Fixpoint tlit (t : trie) (s : subst) (pre : pos) (g : gstr) (x : pos) :=
  if x is d :: x then
    let g' := g ++ seg s pre in
    tlit (tins t (key (rcons pre d) g')) s (rcons pre d) g' x
  else t.

(* The extension clause of a connection to the instance [(y, sy)]: the
   siblings at the beta nodes on the way to [y] not covered by a literal of
   the path [t].  [g] is the ground prefix of [pre] in [sy], grown by one
   segment at each node (no ground prefix computed from the root), and a
   covered node is one lookup in the trie (no scan of the path). *)
Fixpoint isibs (t : trie) (sy : subst) (pre : pos) (g : gstr) (y : pos) :=
  if y is d :: y then
    let g' := g ++ seg sy pre in
    let rest := isibs t sy (rcons pre d) g' y in
    if kind_at n pre is KBeta _ _ then
      if tmem t (key (rcons pre d) g') then rest else (rcons pre (~~ d), sy) :: rest
    else rest
  else [::].

End Prefix.

(* A lemma fact [(k, g, b)]: the atom [k] has the value [b] in the world
   of the ground prefix [g]. *)
Definition fact := (nat * gstr * bool)%type.

(* [g] is an initial part of [h]. *)
Definition gpref (g h : gstr) := take (size g) h == g.

(* A literal of polarity [p] and atom [k] whose ground prefix is [g]
   contradicts a fact: a forced atom is forced in the worlds above, an
   atom that is not forced is not forced in the worlds below. *)
Definition closes (fs : seq fact) k g (p : bool) :=
  has (fun f => (f.1.1 == k) && (f.2 == ~~ p) &&
                (if p then gpref g f.1.2 else gpref f.1.2 g)) fs.

(* Certificates.  [IConnL] is [IConn] for a literal that is reused as a
   lemma: the literal is not put on the path (it covers no beta node of
   later walks), its value is a fact for the proof of the extension
   clause, and the opposite value is a fact for the elements after it.
   [ILem] closes a literal by a fact (Otten's lemma, and the reductions to
   a literal proved by [IConnL]).
   The order in which the elements give their facts is chosen by the
   certificate (the order of the search, so that a literal reused as a
   lemma is proved before its uses): [IBeta] proves the first child of a
   beta node first, [IBetaR] the second first, and in an extension clause
   [INth i] proves the element [i] of the elements left ([INext] is
   [INth 0]).
   [IBetaF] and [IBetaS] are [IBeta] and [IBetaR] for a beta node whose
   child proved first is a literal: the other child gets the fact "this
   literal is not realised" (it is not, when the path of the model takes
   the other child), so a literal that needs itself on the path is still
   proved once.  That fact holds only in the other child: the lemma facts
   of the node are those of the child proved first.  The path of the model
   takes the first realised child, the second at the positions [rs] of
   [icheckp]: [IBetaF] is for the nodes not in [rs], [IBetaS] for those in
   [rs]. *)
Inductive icert :=
| ITrue
| IConn of gstr & pos & subst & icerts
| IConnL of gstr & pos & subst & icerts
| ILem
| IAlpha of bool & icert
| IBeta of gstr & icert & icert
| IBetaR of gstr & icert & icert
| IBetaF of gstr & icert & icert
| IBetaS of gstr & icert & icert
with icerts := IDone | INext of icert & icerts | INth of nat & icert & icerts.

Scheme icert_ind2 := Induction for icert Sort Prop
  with icerts_ind2 := Induction for icerts Sort Prop.
Combined Scheme icert_icerts_ind from icert_ind2, icerts_ind2.

(* The lemma facts given by the elements of the proof [t] of [(x, s)]:
   the literals proved by [IConnL] in its clause. *)
Fixpoint ilems n (x : pos) (s : subst) (t : icert) : seq fact :=
  match t with
  | IConnL _ _ _ _ => if kind_at n x is KLit p k then [:: (k, gpre n s x, ~~ p)] else [::]
  | IAlpha d t => ilems n (rcons x d) s t
  | IBeta v t0 t1 =>
      ilems n (rcons x false) ((x, v) :: s) t0 ++ ilems n (rcons x true) ((x, v) :: s) t1
  | IBetaR v t0 t1 =>
      ilems n (rcons x true) ((x, v) :: s) t1 ++ ilems n (rcons x false) ((x, v) :: s) t0
  | IBetaF v t0 _ => ilems n (rcons x false) ((x, v) :: s) t0
  | IBetaS v _ t1 => ilems n (rcons x true) ((x, v) :: s) t1
  | _ => [::]
  end.

(* [icheck_el n rs path fs x s t]: [t] proves the instance [(x, s)] with the
   path [path] (a trie: [isibs]) and the facts [fs]; the elements proved
   first give their lemma facts to the others.
   Cost of a connection to [(y, sy)]: [isibs] makes one step per node on
   the way to [y], each a lookup in the trie (the length of a key: the
   position and the ground prefix of the node) and one segment of ground
   prefix added; no step depends on the length of the path.  Putting the
   literal at [x] on the path ([tlit]) is one insertion per node above it.
   Before the trie, [isibs] scanned the whole path at each beta node and
   computed two ground prefixes from the root for each literal of the
   path. *)
Fixpoint icheck_el n (rs : seq pos) path (fs : seq fact) (x : pos) (s : subst) (t : icert) : bool :=
  match t with
  | ITrue => if kind_at n x is KTrue then true else false
  | IConn v y sy ts =>
      if kind_at n x is KLit p k then
        if kind_at n y is KLit q l then
          let sx := (x, v) :: s in
          (q == ~~ p) && (l == k) && (lpre n sx x == lpre n sy y) &&
          let path' := tlit n path sx [::] [::] x in
          icheck_all n rs path' fs (isibs n path' sy [::] [::] y) ts
        else false
      else false
  | IConnL v y sy ts =>
      if kind_at n x is KLit p k then
        if kind_at n y is KLit q l then
          let sx := (x, v) :: s in
          (q == ~~ p) && (l == k) && (lpre n sx x == lpre n sy y) &&
          icheck_all n rs path ((k, gpre n s x, p) :: fs) (isibs n path sy [::] [::] y) ts
        else false
      else false
  | ILem => if kind_at n x is KLit p k then closes fs k (gpre n s x) p else false
  | IAlpha d t =>
      if kind_at n x is KAlpha _ _ then icheck_el n rs path fs (rcons x d) s t else false
  | IBeta v t0 t1 =>
      if kind_at n x is KBeta _ _ then
        icheck_el n rs path fs (rcons x false) ((x, v) :: s) t0 &&
        icheck_el n rs path (ilems n (rcons x false) ((x, v) :: s) t0 ++ fs)
          (rcons x true) ((x, v) :: s) t1
      else false
  | IBetaR v t0 t1 =>
      if kind_at n x is KBeta _ _ then
        icheck_el n rs path fs (rcons x true) ((x, v) :: s) t1 &&
        icheck_el n rs path (ilems n (rcons x true) ((x, v) :: s) t1 ++ fs)
          (rcons x false) ((x, v) :: s) t0
      else false
  | IBetaF v t0 t1 =>
      if kind_at n x is KBeta _ _ then
        if kind_at n (rcons x false) is KLit p k then
          let s' := (x, v) :: s in
          (x \notin rs) && icheck_el n rs path fs (rcons x false) s' t0 &&
          icheck_el n rs path
            ((k, gpre n s' (rcons x false), ~~ p) :: ilems n (rcons x false) s' t0 ++ fs)
            (rcons x true) s' t1
        else false
      else false
  | IBetaS v t0 t1 =>
      if kind_at n x is KBeta _ _ then
        if kind_at n (rcons x true) is KLit p k then
          let s' := (x, v) :: s in
          (x \in rs) && icheck_el n rs path fs (rcons x true) s' t1 &&
          icheck_el n rs path
            ((k, gpre n s' (rcons x true), ~~ p) :: ilems n (rcons x true) s' t1 ++ fs)
            (rcons x false) s' t0
        else false
      else false
  end
with icheck_all n rs path fs (xs : seq (pos * subst)) (ts : icerts) : bool :=
  match ts with
  | IDone => if xs is [::] then true else false
  | INext t ts =>
      if xs is (x, s) :: xs then
        icheck_el n rs path fs x s t && icheck_all n rs path (ilems n x s t ++ fs) xs ts
      else false
  | INth i t ts =>
      let: (x, s) := nth ([::], [::]) xs i in
      (i < size xs) && icheck_el n rs path fs x s t &&
      icheck_all n rs path (ilems n x s t ++ fs) (take i xs ++ drop i.+1 xs) ts
  end.

(* Start rule: prove the root, with polarity 0 and the empty prefix. *)
Definition icheckp f rs t := icheck_el (false, f) rs TLeaf [::] [::] [::] t.

(* With no position where the path of the model prefers the second child
   (no [IBetaS]). *)
Definition icheck f t := icheckp f [::] t.

(* Ground prefixes. *)

(* The ground prefix of [rcons x d] adds the segment of the node at [pre ++ x]. *)
Lemma gpw_rcons n s pre x d : gpw n s pre (rcons x d) = gpw n s pre x ++ seg n s (pre ++ x).
Proof. by elim: x pre => [|e x IH] pre /=; rewrite ?cats0 // IH catA -cat_rcons. Qed.

(* A ground prefix only reads the values of the positions above it. *)
Lemma gpw_ext n s s' pre x :
  (forall r, size r < size (pre ++ x) -> look s r = look s' r) ->
  gpw n s pre x = gpw n s' pre x.
Proof.
elim: x pre => //= d x IH pre Hs; rewrite -cat_rcons in Hs; rewrite IH //.
by congr (_ ++ _); rewrite /seg Hs // size_cat size_rcons addSn ltnS leq_addr.
Qed.

(* A child of a beta node that is a literal. *)
Lemma kind_lit_child n x c0 c1 d p k : kind_at n x = KBeta c0 c1 ->
  kind_at n (rcons x d) = KLit p k -> (if d then c1 else c0) = (p, FAtom k).
Proof.
rewrite /kind_at sub_rcons; case: (sub n x) => //= m Hm.
rewrite Hm /= {Hm}; case: d.
- by case: c1 => [[] []] //= ? [-> ->].
by case: c0 => [[] []] //= ? [-> ->].
Qed.

(* A value given at [q] does not change the value of a shorter position. *)
Lemma look_cons s q t r : size r < size q -> look ((q, t) :: s) r = look s r.
Proof. by move=> Hr; rewrite /look /=; case: eqP => // Eq; move: Hr; rewrite Eq ltnn. Qed.

Section Kripke.

(* A finite Kripke model. *)
Variables (W : finType) (le : rel W) (val : nat -> W -> bool).
Hypotheses (le_refl : reflexive le) (le_trans : transitive le)
  (val_mono : forall k w w', le w w' -> val k w -> val k w').

Fixpoint forces w f :=
  match f with
  | FAtom k => val k w
  | FTop => true
  | FBot => false
  | FAnd a b => forces w a && forces w b
  | FOr a b => forces w a || forces w b
  | FImp a b => [forall w', le w w' ==> forces w' a ==> forces w' b]
  | FBool a => forces w a
  end.

(* A node is realised in a world: forced for polarity 1, not forced for
   polarity 0. *)
Definition realised (m : node) w := forces w m.2 == m.1.

Variables (n : node) (w0 : W) (rs : seq pos).

(* The function of the prefix constant [c]: at an implication [a ⇒ b]
   with polarity 0, a world above where [a] is forced and [b] is not, if
   there is one. *)
Definition fw (c : pos) w :=
  if sub n c is Some (false, FImp a b) then
    if [pick w' | le w w' && forces w' a && ~~ forces w' b] is Some w' then w' else w
  else w.

(* The world of a ground prefix. *)
Definition wd (g : gstr) := foldl (fun w c => fw c w) w0 g.

(* [fw c w] is a world above [w]. *)
Lemma le_fw c w : le w (fw c w).
Proof.
rewrite /fw; case: (sub n c) => [[[] [|||||a b|]]|] //.
by case: pickP => // w' /andP[/andP[]].
Qed.

(* A longer ground prefix gives a world above. *)
Lemma le_wd_cat g h : le (wd g) (wd (g ++ h)).
Proof.
rewrite /wd foldl_cat; elim: h (foldl _ w0 g) => //= c h IH w.
exact: le_trans (le_fw c w) (IH _).
Qed.

(* The path: at a beta node, the first child realised in the world of the
   prefix of the children; the second child first at the positions [rs]. *)
Definition stepK s x d :=
  let w := wd (gpre n s (rcons x d)) in
  match kind_at n x with
  | KAlpha _ _ => true
  | KBeta c0 c1 => d == if x \in rs then realised c1 w else ~~ realised c0 w
  | _ => false
  end.

Fixpoint onw s pre x := if x is d :: x then stepK s pre d && onw s (rcons pre d) x else true.

Definition onK s x := onw s [::] x.

(* [rcons x d] is on the path when [x] is and the step [d] at [pre ++ x] is. *)
Lemma onw_rcons s pre x d : onw s pre (rcons x d) = onw s pre x && stepK s (pre ++ x) d.
Proof.
elim: x pre => [|e x IH] pre /=; first by rewrite cats0 andbT.
by rewrite IH andbA -cat_rcons.
Qed.

(* The same from the root. *)
Lemma onK_rcons s x d : onK s (rcons x d) = onK s x && stepK s x d.
Proof. by rewrite /onK onw_rcons. Qed.

(* A prefix of a position on the path is on the path. *)
Lemma onw_cat s pre x y : onw s pre (x ++ y) -> onw s pre x.
Proof. by elim: x pre => //= d x IH pre /andP[-> /IH]. Qed.

(* The path only reads the values of the positions above it. *)
Lemma onw_ext s s' pre x :
  (forall r, size r < size (pre ++ x) -> look s r = look s' r) ->
  onw s pre x = onw s' pre x.
Proof.
elim: x pre => //= d x IH pre Hs; rewrite -cat_rcons in Hs; rewrite IH //.
rewrite /stepK /gpre (@gpw_ext _ s s') // => r; rewrite /= => Hr; apply: Hs.
by rewrite size_cat (leq_trans Hr) // leq_addr.
Qed.

(* Giving a value to the variable at [x] does not move [x]. *)
Lemma onK_cons s x v : onK ((x, v) :: s) x = onK s x.
Proof. by apply: onw_ext => r Hr; apply: look_cons. Qed.

Hypothesis root_realised : realised n w0.

(* The children of a realised node, read in the world of their prefix. *)
Lemma realised_child s x m d : sub n x = Some m -> realised m (wd (gpre n s x)) ->
  stepK s x d -> exists2 m', sub n (rcons x d) = Some m' &
                        realised m' (wd (gpre n s (rcons x d))).
Proof.
move=> Hm Hr; rewrite /stepK /kind_at sub_rcons Hm /= /gpre gpw_rcons /= /seg Hm.
set w := wd (gpw n s [::] x) in Hr *.
case: m Hm Hr => [[] [k|||a b|a b|a b|a]] Hm //=; rewrite /realised /= ?cats0 -/w.
all: rewrite ?eqb_id ?eqbF_neg ?negbK.
- by move=> /andP[Ha Hb] _; eexists; first by []; case: (d); rewrite /= ?Ha ?Hb.
- move=> Hab /eqP->; eexists; first by [].
  by case: (x \in rs); move: Hab; case Ea: (forces w a); case Eb: (forces w b) => //= _; rewrite ?Ea ?Eb.
- move=> /forallP/(_ (wd (gpw n s [::] x ++ look s x))) Hab /eqP->.
  eexists; first by []; rewrite le_wd_cat /= in Hab.
  by case: (x \in rs); move: Hab; case Ea: (forces _ a); case Eb: (forces _ b) => //= _; rewrite ?Ea ?Eb.
- move=> Hab /eqP->; eexists; first by [].
  by case: (x \in rs); move: Hab; case Ea: (forces w a); case Eb: (forces w b) => //= _; rewrite ?Ea ?Eb.
- rewrite negb_or => /andP[Ha Hb] _; eexists; first by [].
  by case: (d); rewrite /= ?(negbTE Ha) ?(negbTE Hb).
- move=> /forallPn[w' Hw'] _; eexists; first by [].
  rewrite /wd foldl_cat /= -/(wd _) /fw Hm -/w.
  case: pickP => [w'' /andP[/andP[_ Ha] Hb]|Hn].
    by case: (d); rewrite /= ?Ha ?(negbTE Hb).
  by move: Hw' (Hn w'); rewrite !negb_imply => /andP[-> /andP[-> ->]].
Qed.

(* The nodes on the path are realised in the world of their prefix. *)
Lemma onK_realised s x : onK s x ->
  exists2 m, sub n x = Some m & realised m (wd (gpre n s x)).
Proof.
elim/last_ind: x => [_|x d IH]; first by exists n.
rewrite onK_rcons => /andP[/IH [m Hm Hr] Hd].
exact: realised_child Hm Hr Hd.
Qed.

(* A literal on the path is realised in the world of its own prefix. *)
Lemma onK_lit s x p k : onK s x -> kind_at n x = KLit p k -> val k (wd (lpre n s x)) = p.
Proof.
move=> /onK_realised [m Hm]; rewrite /kind_at /lpre /own Hm.
case: m Hm => [[] [k'|||a b|a b|a b|a]] Hm //=.
all: rewrite /realised /= => /eqP Hk [<- <-].
- by apply: val_mono (le_wd_cat _ _) _; rewrite Hk.
- by rewrite /wd foldl_cat /= /fw Hm.
Qed.

(* At a beta node on the path, the path takes one of the children. *)
Lemma onK_beta_or s x v c0 c1 : onK s x -> kind_at n x = KBeta c0 c1 ->
  onK ((x, v) :: s) (rcons x false) || onK ((x, v) :: s) (rcons x true).
Proof.
move=> Hx Ex; rewrite !onK_rcons onK_cons Hx /stepK Ex /gpre !gpw_rcons /=.
by case: (_ \in _); case: (realised _ _).
Qed.

(* The path takes the second child when the first is not realised, the
   first child when the second is not realised at the positions [rs]. *)
Lemma onK_second s x c0 c1 : kind_at n x = KBeta c0 c1 -> x \notin rs ->
  onK s (rcons x true) -> ~~ realised c0 (wd (gpre n s (rcons x false))).
Proof.
move=> Ex /negbTE Hrs; rewrite onK_rcons /stepK Ex Hrs /gpre !gpw_rcons /=.
by case/andP => _ /eqP <-.
Qed.

(* At a beta node of [rs], the path takes the first child only when the
   second is not realised. *)
Lemma onK_first s x c0 c1 : kind_at n x = KBeta c0 c1 -> x \in rs ->
  onK s (rcons x false) -> ~~ realised c1 (wd (gpre n s (rcons x true))).
Proof.
move=> Ex Hrs; rewrite onK_rcons /stepK Ex Hrs /gpre !gpw_rcons /=.
by case/andP => _ /eqP <-.
Qed.

(* The trie of a path on the path of the model: each key is that of a
   node above a literal on the path, with its ground prefix there. *)
Definition trie_ok (t : trie) := forall q g, tmem t (key q g) ->
  exists sx, exists2 x, pref q x & gpre n sx q = g /\ onK sx x.

(* The empty trie holds no key. *)
Lemma tmem_leaf k : tmem TLeaf k = false.
Proof. by elim: k. Qed.

(* The empty trie is correct. *)
Lemma trie_ok_leaf : trie_ok TLeaf.
Proof. by move=> q g; rewrite tmem_leaf. Qed.

(* [rcons pre d] is a prefix of [pre ++ d :: x]. *)
Lemma pref_rcons_cat pre d x : pref (rcons pre d) (pre ++ d :: x).
Proof. by rewrite /pref -cat_rcons take_size_cat. Qed.

(* The keys that [tlit] adds are those of the nodes above the literal. *)
Lemma tlit_mem t s pre g x q g0 : g = gpre n s pre ->
  tmem (tlit n t s pre g x) (key q g0) ->
  tmem t (key q g0) \/ (pref q (pre ++ x) /\ gpre n s q = g0).
Proof.
elim: x t pre g => [|d x IH] t pre g Hg /=; first by left.
have Hg' : g ++ seg n s pre = gpre n s (rcons pre d) by rewrite Hg /gpre gpw_rcons.
case/(IH _ _ _ Hg') => [|[Hq Hg0]]; last by right; rewrite cat_rcons in Hq.
rewrite tmem_ins => /orP[/eqP /key_inj [-> ->]|]; last by left.
by right; split; [apply: pref_rcons_cat | rewrite Hg'].
Qed.

(* Adding a literal of the path keeps the trie correct. *)
Lemma trie_ok_lit t s x : trie_ok t -> onK s x -> trie_ok (tlit n t s [::] [::] x).
Proof.
move=> Ht Hx q g /(@tlit_mem _ _ _ _ _ _ _ (erefl : [::] = gpre n s [::])) [/Ht //|[Hq Hg]].
by exists s; exists x.
Qed.

(* A literal of the path covers the direction it lies in. *)
Lemma tcov t s pre d : trie_ok t ->
  tmem t (key (rcons pre d) (gpre n s (rcons pre d))) -> stepK s pre d.
Proof.
move=> Ht /Ht [sp [p /eqP Hpre [Hg Hp]]].
move: Hp; rewrite /onK -(cat_take_drop (size (rcons pre d)) p) Hpre.
by move=> /onw_cat; rewrite onw_rcons /= /stepK Hg => /andP[].
Qed.

(* Walking to the instance [(pre ++ y, sy)], the path reaches it or one of
   the siblings collected. *)
Lemma isibs_on t sy pre g y : g = gpre n sy pre ->
  sub n (pre ++ y) -> onK sy pre -> trie_ok t ->
  onK sy (pre ++ y) \/ exists2 e, e \in isibs n t sy pre g y & onK e.2 e.1.
Proof.
elim: y pre g => [|d y IH] pre g Hg; first by rewrite cats0; left.
rewrite -cat_rcons => Hsub Hpre Ht /=.
have Hg' : g ++ seg n sy pre = gpre n sy (rcons pre d) by rewrite Hg /gpre gpw_rcons.
have Hd : child (kind_at n pre) d.
  move: Hsub; rewrite sub_cat sub_rcons /kind_at.
  by case: (sub n pre) => //= m; case: (child _ d).
have Hstep : stepK sy pre d -> onK sy (rcons pre d) by rewrite onK_rcons Hpre.
have Hnext : onK sy (rcons pre d) -> onK sy (rcons pre d ++ y) \/
    exists2 e, e \in isibs n t sy (rcons pre d) (g ++ seg n sy pre) y & onK e.2 e.1.
  by move=> H; apply: IH.
case E: (kind_at n pre) Hd Hstep => [||| c0 c1 | c0 c1] // _ Hstep.
  by apply: Hnext; apply: Hstep; rewrite /stepK E.
rewrite Hg'; have [Hcov|Hncov] := boolP (tmem _ _).
  by rewrite -Hg'; apply: Hnext; apply: Hstep; apply: tcov Hcov.
rewrite -Hg'; have [Hon|Hoff] := boolP (onK sy (rcons pre d)).
  by case: (Hnext Hon) => [|[e ein He]]; [left|right; exists e; rewrite // inE ein orbT].
right; exists (rcons pre (~~ d), sy); first by rewrite inE eqxx.
move: Hoff; rewrite /= !onK_rcons Hpre /= /stepK E /gpre !gpw_rcons.
by case: (_ \in _); case: (realised _ _); case: (d).
Qed.

(* The facts hold in the model. *)
Definition facts_ok (fs : seq fact) := all (fun f => val f.1.1 (wd f.1.2) == f.2) fs.

(* The facts of a concatenation hold when those of both parts hold. *)
Lemma facts_ok_cat fs gs : facts_ok (fs ++ gs) = facts_ok fs && facts_ok gs.
Proof. exact: all_cat. Qed.

(* A ground prefix extended by [gpref] gives a world above. *)
Lemma le_wd_gpref g h : gpref g h -> le (wd g) (wd h).
Proof.
move=> /eqP Hg; have := le_wd_cat (take (size g) h) (drop (size g) h).
by rewrite cat_take_drop Hg.
Qed.

(* A literal closed by facts has the opposite value. *)
Lemma closes_val fs k g p : facts_ok fs -> closes fs k g p -> val k (wd g) = ~~ p.
Proof.
move=> /allP Hfs /hasP[[[k' g'] b] Hin /andP[/andP[/= /eqP Ek /eqP Hb] Hpref]].
have /eqP /= := Hfs _ Hin; rewrite Ek Hb => Hv; clear Hb.
case: p Hv Hpref => /= Hv Hpref.
  by apply/negbTE/negP => /(val_mono (le_wd_gpref Hpref)); rewrite Hv.
by apply: val_mono (le_wd_gpref Hpref) _; rewrite Hv.
Qed.

(* A literal on the path is realised in the world of its prefix. *)
Lemma onK_val s x p k : onK s x -> kind_at n x = KLit p k -> val k (wd (gpre n s x)) = p.
Proof.
move=> /onK_realised [m Hm]; rewrite /kind_at Hm.
by case: m Hm => [[] [k'|||a b|a b|a b|a]] Hm //=; rewrite /realised /= => /eqP Hk [<- <-].
Qed.

(* The value of a literal in the world of its prefix is its value in the
   world of its prefix and its own symbol. *)
Lemma val_lpre s x v p k : kind_at n x = KLit p k ->
  val k (wd (gpre n s x)) = p -> val k (wd (lpre n ((x, v) :: s) x)) = p.
Proof.
rewrite /kind_at /lpre /own; case Hm: (sub n x) => [m|] //.
have -> : gpre n ((x, v) :: s) x = gpre n s x.
  by apply: gpw_ext => r; rewrite /= => Hr; apply: look_cons.
case: m Hm => [[] [k'|||a b|a b|a b|a]] Hm //= [<- <-] Hv.
  by apply: val_mono (le_wd_cat _ _) _; rewrite Hv.
by rewrite /wd foldl_cat /= -/(wd _) /fw Hm.
Qed.

(* The invariant: a derivation of an instance whose path is on the path
   of the model, with facts that hold, has no element on it, and its lemma
   facts hold. *)
Lemma icheck_onK :
  (forall t path fs x s, icheck_el n rs path fs x s t ->
     trie_ok path -> facts_ok fs ->
     facts_ok (ilems n x s t) /\ ~~ onK s x) /\
  (forall ts path fs xs, icheck_all n rs path fs xs ts ->
     trie_ok path -> facts_ok fs ->
     (exists2 e, e \in xs & onK e.2 e.1) -> False).
Proof.
apply: icert_icerts_ind =>
  [|v y sy ts IH|v y sy ts IH||d t IH|v t0 IH0 t1 IH1|v t0 IH0 t1 IH1|v t0 IH0 t1 IH1|v t0 IH0 t1 IH1||t IHt ts IHts|i t IHt ts IHts] path fs.
- move=> x s /= Hk _ _; split=> //; apply/negP => /onK_realised [m Hm]; move: Hk.
  by rewrite /kind_at Hm; case: m {Hm} => [[] []].
- move=> x s /=; case Ex: (kind_at n x) => [p k||||] //.
  case Ey: (kind_at n y) => [q l||||] //.
  move=> /andP[/andP[/andP[/eqP Hq /eqP Hl] /eqP Hxy] Hts] Hpath Hfs; split=> //.
  apply/negP => Hx.
  have Hx' : onK ((x, v) :: s) x by rewrite onK_cons.
  have Hpath' := trie_ok_lit Hpath Hx'.
  have Hsub : sub n ([::] ++ y) by move: Ey; rewrite /kind_at; case: (sub n y).
  case: (isibs_on (erefl : [::] = gpre n sy [::]) Hsub (isT : onK sy [::]) Hpath') => [/= Hy|]; last exact: IH Hts Hpath' Hfs.
  move: (onK_lit Hx' Ex) (onK_lit Hy Ey); rewrite Hxy Hl Hq => ->.
  by case: (p).
- move=> x s /=; case Ex: (kind_at n x) => [p k||||] //.
  case Ey: (kind_at n y) => [q l||||] //.
  move=> /andP[/andP[/andP[/eqP Hq /eqP Hl] /eqP Hxy] Hts] Hpath Hfs.
  have Hv : val k (wd (gpre n s x)) = ~~ p.
    case: (boolP (val k (wd (gpre n s x)) == p)) => [/eqP Hp|]; last by case: (p); case: (val _ _).
    have Hfs' : facts_ok ((k, gpre n s x, p) :: fs) by rewrite /facts_ok /= Hp eqxx.
    have Hsub : sub n ([::] ++ y) by move: Ey; rewrite /kind_at; case: (sub n y).
    case: (isibs_on (erefl : [::] = gpre n sy [::]) Hsub (isT : onK sy [::]) Hpath) => [/= Hy|]; last first.
      by move=> He; case: (IH _ _ _ Hts Hpath Hfs' He).
    move: (val_lpre v Ex Hp) (onK_lit Hy Ey); rewrite Hxy Hl Hq => ->.
    by case: (p).
  split; first by rewrite /facts_ok /= Hv eqxx.
  by apply/negP => /onK_val /(_ Ex); rewrite Hv; case: (p).
- move=> x s /=; case Ex: (kind_at n x) => [p k||||] // Hc _ Hfs; split=> //.
  by apply/negP => /onK_val /(_ Ex); rewrite (closes_val Hfs Hc); case: (p).
- move=> x s /=; case Ex: (kind_at n x) => [||| c0 c1 | c0 c1] // Ht Hpath Hfs.
  have [Hl Hn] := IH _ _ _ _ Ht Hpath Hfs; split=> //; apply: contra Hn => Hx.
  by rewrite onK_rcons Hx /stepK Ex.
- move=> x s /=; case Ex: (kind_at n x) => [|||| c0 c1] // /andP[Ht0 Ht1] Hpath Hfs.
  have [Hl0 Hn0] := IH0 _ _ _ _ Ht0 Hpath Hfs.
  have Hfs1 : facts_ok (ilems n (rcons x false) ((x, v) :: s) t0 ++ fs).
    by rewrite facts_ok_cat Hl0.
  have [Hl1 Hn1] := IH1 _ _ _ _ Ht1 Hpath Hfs1.
  split; first by rewrite facts_ok_cat Hl0.
  apply/negP => Hx; have /orP[] := onK_beta_or v Hx Ex => Hon.
    by move: Hn0; rewrite Hon.
  by move: Hn1; rewrite Hon.
- move=> x s /=; case Ex: (kind_at n x) => [|||| c0 c1] // /andP[Ht1 Ht0] Hpath Hfs.
  have [Hl1 Hn1] := IH1 _ _ _ _ Ht1 Hpath Hfs.
  have Hfs0 : facts_ok (ilems n (rcons x true) ((x, v) :: s) t1 ++ fs).
    by rewrite facts_ok_cat Hl1.
  have [Hl0 Hn0] := IH0 _ _ _ _ Ht0 Hpath Hfs0.
  split; first by rewrite facts_ok_cat Hl1.
  apply/negP => Hx; have /orP[] := onK_beta_or v Hx Ex => Hon.
    by move: Hn0; rewrite Hon.
  by move: Hn1; rewrite Hon.
- move=> x s /=; case Ex: (kind_at n x) => [|||| c0 c1] //.
  case E0: (kind_at n (rcons x false)) => [p k||||] // /andP[/andP[Hrs Ht0] Ht1] Hpath Hfs.
  have [Hl0 Hn0] := IH0 _ _ _ _ Ht0 Hpath Hfs; split=> //.
  apply/negP => Hx; have /orP[Hon|Hon] := onK_beta_or v Hx Ex.
    by move: Hn0; rewrite Hon.
  have Hf : val k (wd (gpre n ((x, v) :: s) (rcons x false))) = ~~ p.
    move: (onK_second Ex Hrs Hon); rewrite (kind_lit_child Ex E0) /realised /=.
    by case: (p); case: (val _ _).
  have Hfs1 : facts_ok ((k, gpre n ((x, v) :: s) (rcons x false), ~~ p) ::
                         ilems n (rcons x false) ((x, v) :: s) t0 ++ fs).
    by rewrite /facts_ok /= Hf eqxx /= -/(facts_ok _) facts_ok_cat Hl0.
  by have [_] := IH1 _ _ _ _ Ht1 Hpath Hfs1; rewrite Hon.
- move=> x s /=; case Ex: (kind_at n x) => [|||| c0 c1] //.
  case E1: (kind_at n (rcons x true)) => [p k||||] // /andP[/andP[Hrs Ht1] Ht0] Hpath Hfs.
  have [Hl1 Hn1] := IH1 _ _ _ _ Ht1 Hpath Hfs; split=> //.
  apply/negP => Hx; have /orP[Hon|Hon] := onK_beta_or v Hx Ex; last first.
    by move: Hn1; rewrite Hon.
  have Hf : val k (wd (gpre n ((x, v) :: s) (rcons x true))) = ~~ p.
    move: (onK_first Ex Hrs Hon); rewrite (kind_lit_child Ex E1) /realised /=.
    by case: (p); case: (val _ _).
  have Hfs0 : facts_ok ((k, gpre n ((x, v) :: s) (rcons x true), ~~ p) ::
                         ilems n (rcons x true) ((x, v) :: s) t1 ++ fs).
    by rewrite /facts_ok /= Hf eqxx /= -/(facts_ok _) facts_ok_cat Hl1.
  by have [_] := IH0 _ _ _ _ Ht0 Hpath Hfs0; rewrite Hon.
- by case=> [|[x s] xs] // _ _ _ [].
- case=> //= -[x s] xs /andP[Ht Hts] Hpath Hfs [e].
  have [Hl Hn] := IHt _ _ _ _ Ht Hpath Hfs.
  rewrite inE => /orP[/eqP->|ein] He; first by move: Hn; rewrite He.
  apply: IHts Hts Hpath _ _; first by rewrite facts_ok_cat Hl.
  by exists e.
- move=> xs /=; case Ei: (nth _ xs i) => [x s] /andP[/andP[Hi Ht] Hts] Hpath Hfs [e].
  have [Hl Hn] := IHt _ _ _ _ Ht Hpath Hfs.
  have Hxs : xs = take i xs ++ (x, s) :: drop i.+1 xs by rewrite -Ei -drop_nth // cat_take_drop.
  rewrite {1}Hxs mem_cat inE orbCA => /orP[/eqP->|ein] He; first by move: Hn; rewrite He.
  apply: IHts Hts Hpath _ _; first by rewrite facts_ok_cat Hl.
  by exists e; rewrite // mem_cat.
Qed.

End Kripke.

(* A checked intuitionistic connection proof of [f], with the positions
   [rs], is forced in every world of every finite Kripke model. *)
Theorem icheckp_sound f rs t : icheckp f rs t ->
  forall (W : finType) (le : rel W) (val : nat -> W -> bool),
  reflexive le -> transitive le -> (forall k w w', le w w' -> val k w -> val k w') ->
  forall w, forces le val w f.
Proof.
move=> Ht W le val le_refl le_trans val_mono w; apply/negPn/negP => Hf.
have Hn : realised le val (false, f) w by rewrite /realised /= (negbTE Hf).
have [H _] := icheck_onK le_refl le_trans val_mono rs Hn.
have Hpath := trie_ok_leaf le val (false, f) w rs.
by have [_ /negP] := H t TLeaf [::] [::] [::] Ht Hpath isT; apply.
Qed.

(* The same, with no position [rs] (no [IBetaS]). *)
Theorem icheck_sound f t : icheck f t ->
  forall (W : finType) (le : rel W) (val : nat -> W -> bool),
  reflexive le -> transitive le -> (forall k w w', le w w' -> val k w -> val k w') ->
  forall w, forces le val w f.
Proof. exact: icheckp_sound. Qed.
