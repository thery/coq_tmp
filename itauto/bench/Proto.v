(* Prototypes (unproved) of the dropped choices, against the current
   solver (same full flag, lazy split, reduce, shrinking split
   candidates; only the named part differs). *)
From mathcomp Require Import boot.
From ItautoMC Require Import Form Lit Num NumInt Solver.
Module IS := Make IntNum.
Import IS.
Local Notation key := IntNum.key.
Local Notation klit := (lit IntNum.key).
Local Notation kresult := (result IntNum.key).

(* The result as a number: 0 proved, 1 Valid with literals, 2 stuck, 3 fuel. *)
Definition code {T} (r : result T) := match r with Valid [::] => 0 | Valid _ => 1 | Stuck _ => 2 | OutOfFuel => 3 end.

(* ---------- two watched literals *)
Definition cmap := IntNum.map (seq klit * (klit * klit)).
Definition wmap := IntNum.map (seq key * seq key).
Definition wget (W : wmap) (l : klit) :=
  if IntNum.find (var l) W is Some p then if l is Pos _ then p.1 else p.2 else [::].
Definition wset (W : wmap) (l : klit) (ids : seq key) : wmap :=
  let p := odflt ([::], [::]) (IntNum.find (var l) W) in
  IntNum.upd (var l) (Some (if l is Pos _ then (ids, p.2) else (p.1, ids))) W.
Definition wadd W l i := wset W l (i :: wget W l).
Definition unit_of U (c : seq klit) : option (option klit * seq klit) :=
  match reduce U c with
  | Some [::] => Some (None, cdeps U c)
  | Some [:: l] => Some (Some l, cdeps U c)
  | _ => None
  end.
(* a literal of c, other than the watches, not refuted *)
Fixpoint repl U w1 w2 (c : seq klit) :=
  if c is r :: c' then
    if r == w1 then repl U w1 w2 c' else if r == w2 then repl U w1 w2 c' else
    if assigned U (neg r) then repl U w1 w2 c' else Some r
  else None.
Fixpoint visit U (w : klit) (ids : seq key) (C : cmap) (W : wmap)
  : seq key * cmap * wmap * option (option klit * seq klit) :=
  if ids is i :: ids' then
    if IntNum.find i C is Some (c, (w1, w2)) then
      let o := if w1 == w then w2 else w1 in
      if assigned U o then
        let: (ks, C', W', r) := visit U w ids' C W in (i :: ks, C', W', r)
      else if repl U w1 w2 c is Some r then
        visit U w ids' (IntNum.upd i (Some (c, (o, r))) C) (wadd W r i)
      else match unit_of U c with
        | Some x => (i :: ids', C, W, Some x)
        | None => let: (ks, C', W', r) := visit U w ids' C W in (i :: ks, C', W', r)
        end
    else visit U w ids' C W
  else ([::], C, W, None).
Section W.
Variables (nm : IntNum.map node) (dm : IntNum.map bool) (cs : seq (seq klit)).
Definition wprop U (Q : seq klit) (full : bool) C W :=
  if Q is l :: _ then
    let w := neg l in
    let: (ks, C', W', r) := visit U w (wget W w) C W in (wset W' w ks, C', r)
  else (W, C, if full then find_unit U cs else None).
Fixpoint wprove n (arr : seq key) (U : umap) (C : cmap) (W : wmap) (L Q : seq klit) (full : bool)
    (S : seq (seq klit)) (g : option key) : kresult :=
  if n is n'.+1 then
    if closed U g is Some d then Valid d else
    let: (W', C', r) := wprop U Q full C W in
    match r with
    | Some (None, d) => Valid d
    | Some (Some l, d) => push l d U (fun U' => wprove n' arr U' C' W' (l :: L) (l :: Q) full S g)
    | None =>
      if Q is _ :: Q' then wprove n' arr U C' W' L Q' full S g else
      let: (sp, S') := find_split nm dm (g == None) U S in
      match sp with
      | Some (c, d) =>
        try_branches (fun l => push l [:: l] U (fun U' => wprove n' arr U' C' W' (l :: L) [:: l] false S' g)) c d
      | None =>
        try_arrows (prove_arrow nm dm (fun a V L' Q f S h => wprove n' a V C' W' L' Q f S h) arr U L S')
          (fun i d => push (Pos i) d U (fun U' => wprove n' arr U' C' W' (Pos i :: L) [:: Pos i] false S' g))
          (Stuck [::]) U arr
      end
    end
  else OutOfFuel.
End W.
Definition winit (cs : seq (seq klit)) : cmap * wmap :=
  let fix go i cs C W :=
    if cs is c :: cs' then
      let k := IntNum.key_of i in
      match c with
      | w1 :: w2 :: _ => go i.+1 cs' (IntNum.upd k (Some (c, (w1, w2))) C) (wadd (wadd W w1 k) w2 k)
      | _ => go i.+1 cs' C W
      end
    else (C, W) in
  go 0 cs (IntNum.empty _) (IntNum.empty _).

(* ---------- binary clauses apart *)
Definition bocc := IntNum.map (seq (klit * seq klit) * seq (klit * seq klit)).
Definition bocc_of (O : bocc) (l : klit) :=
  if IntNum.find (var l) O is Some p then if l is Pos _ then p.1 else p.2 else [::].
Definition bocc_add (O : bocc) (m : klit) (c : seq klit) (l : klit) : bocc :=
  let p := odflt ([::], [::]) (IntNum.find (var l) O) in
  IntNum.upd (var l) (Some (if l is Pos _ then ((m, c) :: p.1, p.2) else (p.1, (m, c) :: p.2))) O.
Definition boccs (cs : seq (seq klit)) : bocc :=
  foldl (fun O c => if c is [:: a; b] then bocc_add (bocc_add O b c a) a c b else O) (IntNum.empty _) cs.
Fixpoint bunit (U : umap) (bs : seq (klit * seq klit)) :=
  if bs is (m, c) :: bs' then
    if IntNum.find (var m) U is Some u then
      if u.1 == m then bunit U bs' else Some (None, cdeps U c)
    else Some (Some m, cdeps U c)
  else None.
(* the same, the literal x (false) checked only when a unit or a conflict is found *)
Fixpoint bunitx (U : umap) (x : klit) (bs : seq (klit * seq klit)) :=
  if bs is (m, c) :: bs' then
    if IntNum.find (var m) U is Some u then
      if u.1 == m then bunitx U x bs' else
      if assigned U (neg x) then Some (None, cdeps U c) else bunitx U x bs'
    else if assigned U (neg x) then Some (Some m, cdeps U c) else bunitx U x bs'
  else None.
Section B.
Variables (chk : bool) (nm : IntNum.map node) (dm : IntNum.map bool) (cs : seq (seq klit)) (O : occ) (B : bocc).
Definition bfind U Q full :=
  if Q is l :: _ then
    if (if chk then bunitx U (neg l) (bocc_of B (neg l)) else bunit U (bocc_of B (neg l))) is Some r then Some r else find_unit U (occ_of O (neg l))
  else if full then find_unit U cs else None.
Fixpoint bprove n (arr : seq key) (U : umap) (L Q : seq klit) (full : bool)
    (S : seq (seq klit)) (g : option key) : kresult :=
  if n is n'.+1 then
    if closed U g is Some d then Valid d else
    match bfind U Q full with
    | Some (None, d) => Valid d
    | Some (Some l, d) => push l d U (fun U' => bprove n' arr U' (l :: L) (l :: Q) full S g)
    | None =>
      if Q is _ :: Q' then bprove n' arr U L Q' full S g else
      let: (sp, S') := find_split nm dm (g == None) U S in
      match sp with
      | Some (c, d) =>
        try_branches (fun l => push l [:: l] U (fun U' => bprove n' arr U' (l :: L) [:: l] false S' g)) c d
      | None =>
        try_arrows (prove_arrow nm dm (bprove n') arr U L S')
          (fun i d => push (Pos i) d U (fun U' => bprove n' arr U' (Pos i :: L) [:: Pos i] false S' g))
          (Stuck [::]) U arr
      end
    end
  else OutOfFuel.
End B.

(* ---------- pending units as an option: None = scan all the clauses
   (repeated until no unit), then a queue as now. *)
Section Q.
Variables (nm : IntNum.map node) (dm : IntNum.map bool) (cs : seq (seq klit)) (O : occ).
Fixpoint qprove n (arr : seq key) (U : umap) (L : seq klit) (Q : option (seq klit))
    (S : seq (seq klit)) (g : option key) : kresult :=
  if n is n'.+1 then
    if closed U g is Some d then Valid d else
    match find_unit U (if Q is Some (l :: _) then occ_of O (neg l) else if Q is None then cs else [::]) with
    | Some (None, d) => Valid d
    | Some (Some l, d) => push l d U (fun U' => qprove n' arr U' (l :: L) (if Q is Some Q' then Some (l :: Q') else None) S g)
    | None =>
      if Q is Some (_ :: Q') then qprove n' arr U L (Some Q') S g else
      if Q is None then qprove n' arr U L (Some [::]) S g else
      let: (sp, S') := find_split nm dm (g == None) U S in
      match sp with
      | Some (c, d) =>
        try_branches (fun l => push l [:: l] U (fun U' => qprove n' arr U' (l :: L) (Some [:: l]) S' g)) c d
      | None =>
        try_arrows (prove_arrow nm dm (fun a V L' Q f S h => qprove n' a V L' (Some Q) S h) arr U L S')
          (fun i d => push (Pos i) d U (fun U' => qprove n' arr U' (Pos i :: L) (Some [:: Pos i]) S' g))
          (Stuck [::]) U arr
      end
    end
  else OutOfFuel.
End Q.

(* The variants share the clausal form (v = 0: the solver, as solve_keys).
   v = 1 watched literals, 2 binary clauses apart, 3 option queue, 4 binary
   clauses apart with the false literal checked on a hit, else the solver. *)
Definition psolve (v : nat) (t : seq node) (g : nat) : kresult :=
  if wf t && IntNum.small (size t) && (g < size t) then
    let nm := tab t in let dm := tab (decs t) in
    let: (hs, g') := intro_lits nm dm (IntNum.key_of g) in
    let todo := hs ++ (if g' is Some r then [:: Neg r] else [::]) in
    let: (cs, arr) := clausify nm dm (g' == None) (size todo + (csize t).*2) [::] todo [::] [::] in
    let n := (4 * size t).+1 in
    match v with
    | 1 => let: (C, W) := winit cs in
      push_all [seq (h, [::]) | h <- hs] (IntNum.empty ulit) (fun U => wprove nm dm cs n arr U C W hs hs true cs g')
    | 2 => push_all [seq (h, [::]) | h <- hs] (IntNum.empty ulit)
      (fun U => bprove false nm dm cs (occs [seq c <- cs | 2 < size c]) (boccs cs) n arr U hs hs true cs g')
    | 4 => push_all [seq (h, [::]) | h <- hs] (IntNum.empty ulit)
      (fun U => bprove true nm dm cs (occs [seq c <- cs | 2 < size c]) (boccs cs) n arr U hs hs true cs g')
    | 3 => push_all [seq (h, [::]) | h <- hs] (IntNum.empty ulit) (fun U => qprove nm dm cs (occs cs) n arr U hs None cs g')
    | _ => push_all [seq (h, [::]) | h <- hs] (IntNum.empty ulit) (fun U => prove nm dm cs (occs cs) n arr U hs hs true cs g')
    end
  else OutOfFuel.

(* The clause-length profile: number of clauses of 1, 2, 3, 4..7, 8+ literals. *)
Definition profile (t : seq node) (g : nat) : seq nat :=
    let nm := tab t in let dm := tab (decs t) in
    let: (hs, g') := intro_lits nm dm (IntNum.key_of g) in
    let todo := hs ++ (if g' is Some r then [:: Neg r] else [::]) in
    let: (cs, arr) := clausify nm dm (g' == None) (size todo + (csize t).*2) [::] todo [::] [::] in
    [:: size cs; count (fun c => size c == 1) cs; count (fun c => size c == 2) cs;
        count (fun c => size c == 3) cs; count (fun c => 3 < size c < 8) cs; count (fun c => 7 < size c) cs;
        size arr].
