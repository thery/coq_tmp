(* Counting copy (unproved) of the search of src/Solver.v: the same steps
   in the same order (find_unit on the candidates, case split with
   backjumping, kept implications), with counters.  [stats v t g] gives
   (code, units, decisions, arrow sub-searches, steps, clauses,
   kept implications) for node g of table t (code: 0 proved, 1 Valid with
   literals, 2 stuck, 3 out of fuel). *)
From mathcomp Require Import boot.
From Corelib Require Import PrimInt63.
From ItautoMC Require Import Form Lit Num NumInt Solver.
Module IS := Make IntNum.
Import IS.
Local Notation key := IntNum.key.
Local Notation klit := (lit IntNum.key).
Local Notation kresult := (result IntNum.key).

Definition code {T} (r : result T) := match r with Valid [::] => 0 | Valid _ => 1 | Stuck _ => 2 | OutOfFuel => 3 end.

(* units, decisions, arrow sub-searches, steps (machine integers: unary
   sums overflow the stack) *)
Definition st := (int * int * int * int)%type.
Definition z : st := (0%uint63, 0%uint63, 0%uint63, 0%uint63).
Definition one_u : st := (1%uint63, 0%uint63, 0%uint63, 0%uint63).
Definition one_d : st := (0%uint63, 1%uint63, 0%uint63, 0%uint63).
Definition one_a : st := (0%uint63, 0%uint63, 1%uint63, 0%uint63).
Definition one_s : st := (0%uint63, 0%uint63, 0%uint63, 1%uint63).
Definition sadd (a b : st) : st :=
  let: (u, d, r, s) := a in let: (u', d', r', s') := b in (PrimInt63.add u u', PrimInt63.add d d', PrimInt63.add r r', PrimInt63.add s s').
Definition R := (kresult * st)%type.
Definition bump (x : st) (r : R) : R := (r.1, sadd x r.2).

Definition cpush (l : klit) d U (k : umap -> R) : R :=
  match add l d U with Added U' => bump one_u (k U') | Clash d' => (Valid d', one_u) end.
Fixpoint cpush_all (us : seq ulit) U (k : umap -> R) : R :=
  if us is (l, d) :: us' then cpush l d U (fun U' => cpush_all us' U' k) else k U.

Fixpoint ctry (pr : klit -> R) (c acc : seq klit) (s : st) : R :=
  if c is l :: c' then
    let: (r, s1) := pr l in
    let s := sadd one_d (sadd s s1) in
    match r with
    | Valid d => if l \in d then ctry pr c' ([seq k <- d | k != l] ++ acc) s else (Valid d, s)
    | r => (r, s)
    end
  else (Valid acc, s).

Section C.
Variables (nm : IntNum.map node) (dm : IntNum.map bool) (cs : seq (seq klit)) (O : occ).

(* Split variant v = 1 (prototype): first an open clause with a positive
   literal on an atom, else one with a positive literal, else the first
   (itauto searches its clause map by the key of the watched literal,
   positive literals first, and its atoms have the smallest keys).
   v = 0: find_split of the solver. *)
Variable v : nat.
Fixpoint split_scan1 (classic : bool) U (cs kept : seq (seq klit))
    (pos first : option (seq klit * seq klit)) :=
  if cs is c :: cs' then
    if reduce U c is Some u then
      if (if 1 < size u then if classic then true else all (dec_prem dm) u else false) then
        if lhas (fun l => if l is Pos i then is_atom nm i else false) u then (Some (c, u), catrev kept cs)
        else split_scan1 classic U cs' (c :: kept)
          (if pos is None then if lhas is_pos u then Some (c, u) else None else pos)
          (if first is None then Some (c, u) else first)
      else split_scan1 classic U cs' (c :: kept) pos first
    else split_scan1 classic U cs' kept pos first
  else (if pos is Some _ then pos else first, catrev kept [::]).
Definition vfind_split (classic : bool) U (S : seq (seq klit)) :=
  if v is 1 then
    let: (sp, cs') := split_scan1 classic U S [::] None None in
    (if sp is Some (c, u) then Some (u, cdeps U c) else None, cs')
  else find_split nm dm classic U S.

Definition cprove_arrow
    (pr : seq key -> umap -> seq klit -> seq klit -> bool -> seq (seq klit) -> option key -> R)
    (arr : seq key) U L S i : option (seq klit) * st :=
  let: (hs, g') := intro_lits nm dm i in
  let: (r, s) := cpush_all [seq (h, [:: h]) | h <- hs] U (fun U' => pr (rem i arr) U' (hs ++ L) hs false S g') in
  (if r is Valid d then Some [seq k <- d | k \notin hs] else None, sadd one_a s).

Fixpoint ctry_arrows (sub : key -> option (seq klit) * st) (cont : key -> seq klit -> R)
    (stuck : kresult) U (a : seq key) (s : st) : R :=
  if a is i :: a' then
    if assigned U (Pos i) then ctry_arrows sub cont stuck U a' s else
    let: (o, s1) := sub i in
    if o is Some d then bump (sadd s s1) (cont i d) else ctry_arrows sub cont stuck U a' (sadd s s1)
  else (stuck, s).

Fixpoint cprove n (arr : seq key) (U : umap) (L Q : seq klit) (full : bool)
    (S : seq (seq klit)) (g : option key) : R :=
  bump one_s
  (if n is n'.+1 then
    if closed U g is Some d then (Valid d, z) else
    match find_unit U (cands cs O Q full) with
    | Some (None, d) => (Valid d, z)
    | Some (Some l, d) => cpush l d U (fun U' => cprove n' arr U' (l :: L) (l :: Q) full S g)
    | None =>
      if Q is _ :: Q' then cprove n' arr U L Q' full S g else
      let: (sp, S') := vfind_split (g == None) U S in
      match sp with
      | Some (c, d) =>
        ctry (fun l => cpush l [:: l] U (fun U' => cprove n' arr U' (l :: L) [:: l] false S' g)) c d z
      | None =>
        ctry_arrows (cprove_arrow (cprove n') arr U L S')
          (fun i d => cpush (Pos i) d U (fun U' => cprove n' arr U' (Pos i :: L) [:: Pos i] false S' g))
          (Stuck [::]) U arr z
      end
    end
  else (OutOfFuel, z)).
End C.

Definition stats (v : nat) (t : seq node) (g : nat) :=
  let nm := tab t in let dm := tab (decs t) in
  let: (hs, g') := intro_lits nm dm (IntNum.key_of g) in
  let todo := hs ++ (if g' is Some r then [:: Neg r] else [::]) in
  let: (cs, arr) := clausify nm dm (g' == None) (size todo + (csize t).*2) [::] todo [::] [::] in
  let: (r, (u, d, a, s)) := cpush_all [seq (h, [::]) | h <- hs] (IntNum.empty ulit)
      (fun U => cprove nm dm cs (occs cs) v (4 * csize t).+1 arr U hs hs true cs g') in
  (code r, u, d, a, s, size cs, size arr).
