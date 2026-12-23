(* The [imeson] tactic: intuitionistic propositional logic, with the
   decidable atoms used classically, with no axiom.  Reification and tags as
   in [meson] (database [meson.db], MesonReify.v); each atom with a [MesonDec] instance gives the
   hypothesis [P \/ ~ P] (DESIGN-INT.md, decidable atoms (a)).  The search
   is Dyckhoff's contraction-free calculus G4ip (R. Dyckhoff,
   Contraction-free sequent calculi for intuitionistic logic, JSL 57,
   1992); it builds a sequent proof checked by [MesonLJ.imeson_sound].
   Nothing in this file is trusted. *)

From elpi Require Import elpi.
From mathcomp Require Import ssreflect ssrbool seq.
From Meson Require Export MesonReify MesonLJ.

Elpi Tactic imeson.
Elpi Accumulate Db meson.db.
Elpi Accumulate lp:{{

% Formulas of the search: [flat false f] read back, atoms as their codes.
kind fm type.
type at int -> fm.
type tt, ff fm.
type and, or, imp fm -> fm -> fm.

pred read-fm i:term, o:fm.
read-fm {{ FAtom lp:N }} (at K) :- int N K.
read-fm {{ FTop }} tt.
read-fm {{ FBot }} ff.
read-fm {{ FAnd lp:A lp:B }} (and FA FB) :- read-fm A FA, read-fm B FB.
read-fm {{ FOr lp:A lp:B }} (or FA FB) :- read-fm A FA, read-fm B FB.
read-fm {{ FImp lp:A lp:B }} (imp FA FB) :- read-fm A FA, read-fm B FB.

pred fm->term i:fm, o:term.
fm->term (at K) {{ FAtom lp:N }} :- nat K N.
fm->term tt {{ FTop }}.
fm->term ff {{ FBot }}.
fm->term (and A B) {{ FAnd lp:TA lp:TB }} :- fm->term A TA, fm->term B TB.
fm->term (or A B) {{ FOr lp:TA lp:TB }} :- fm->term A TA, fm->term B TB.
fm->term (imp A B) {{ FImp lp:TA lp:TB }} :- fm->term A TA, fm->term B TB.

% Sequent proofs of MesonLJ.v ([lj]); indices are positions in the
% hypotheses and in the conclusions, new formulas go at the end.
kind pf type.
type ax int -> int -> pf.
type botl, topr int -> pf.
type andl, orr, impr int -> pf -> pf.
type andr, orl, impl int -> pf -> pf -> pf.
type cut fm -> pf -> pf -> pf.

pred pf->term i:pf, o:term.
pf->term (ax N M) {{ Ax lp:TN lp:TM }} :- nat N TN, nat M TM.
pf->term (botl N) {{ BotL lp:TN }} :- nat N TN.
pf->term (topr M) {{ TopR lp:TM }} :- nat M TM.
pf->term (andl N P) {{ AndL lp:TN lp:TP }} :- nat N TN, pf->term P TP.
pf->term (orr M P) {{ OrR lp:TM lp:TP }} :- nat M TM, pf->term P TP.
pf->term (impr M P) {{ ImpR lp:TM lp:TP }} :- nat M TM, pf->term P TP.
pf->term (andr M P Q) {{ AndR lp:TM lp:TP lp:TQ }} :- nat M TM, pf->term P TP, pf->term Q TQ.
pf->term (orl N P Q) {{ OrL lp:TN lp:TP lp:TQ }} :- nat N TN, pf->term P TP, pf->term Q TQ.
pf->term (impl N P Q) {{ ImpL lp:TN lp:TP lp:TQ }} :- nat N TN, pf->term P TP, pf->term Q TQ.
pf->term (cut A P Q) {{ Cut lp:TA lp:TP lp:TQ }} :- fm->term A TA, pf->term P TP, pf->term Q TQ.

% The active hypotheses of a G4ip sequent, once decomposed: atoms ([pr
% code index]), implications [p -> B] waiting for the atom p ([wait p B
% index]), implications [(C -> D) -> B] ([ii C D B index]), and the
% decidable atoms not split yet ([pr code index] of [p \/ ~ p]).
kind waiting type.
type wait int -> fm -> int -> waiting.
kind iimp type.
type ii fm -> fm -> fm -> int -> iimp.
kind state type.
type st list (pair int int) -> list waiting -> list iimp -> list (pair int int) -> state.

% [prove Todo S N G GI M P]: P proves the sequent made of the hypotheses
% Todo (to decompose, with their indices) and S, the goal G at index GI;
% N is the number of hypotheses of the checked sequent, M its number of
% conclusions.  The invertible rules are applied first, without
% backtracking (Dyckhoff 1992, section 3: every rule of G4ip but the
% right rule of [\/] and the left rule of [(C -> D) -> B] is invertible).
pred prove i:list (pair fm int), i:state, i:int, i:fm, i:int, i:int, o:pf.
prove [pr F I|Todo] S N G GI M P :- !, left F I Todo S N G GI M P.
prove [] S N G GI M P :- right G GI S N M P.

pred left i:fm, i:int, i:list (pair fm int), i:state, i:int, i:fm, i:int, i:int, o:pf.
left ff I _ _ _ _ _ _ (botl I) :- !.
left tt _ Todo S N G GI M P :- !, prove Todo S N G GI M P.
left (and A B) I Todo S N G GI M (andl I P) :- !,
  N1 is N + 1, N2 is N + 2, prove [pr A N, pr B N1|Todo] S N2 G GI M P.
left (or A B) I Todo S N G GI M (orl I P Q) :- !, step,
  N1 is N + 1, prove [pr A N|Todo] S N1 G GI M P, prove [pr B N|Todo] S N1 G GI M Q.
left (at K) I _ _ _ (at K) GI _ (ax I GI) :- !.
left (at K) I Todo (st As Ws Is Ds) N G GI M P :- !,
  std.partition Ws (w\ sigma B J\ w = wait K B J) Fire Ws1,
  fire Fire I M N Todo Todo1 N1 P1 P,
  prove Todo1 (st [pr K I|As] Ws1 Is Ds) N1 G GI M P1.
left (imp (at K) B) I Todo (st As Ws Is Ds) N G GI M P :- !,
  if (known K As J)
     (P = impl I (ax J M) P1, N1 is N + 1, prove [pr B N|Todo] (st As Ws Is Ds) N1 G GI M P1)
     (prove Todo (st As [wait K B I|Ws] Is Ds) N G GI M P).
left (imp tt B) I Todo S N G GI M (impl I (topr M) P) :- !,
  N1 is N + 1, prove [pr B N|Todo] S N1 G GI M P.
left (imp ff _) _ Todo S N G GI M P :- !, prove Todo S N G GI M P.
left (imp (and C D) B) I Todo S N G GI M
     (cut F (impr M (impr 0 (impl I (andr 1 (ax N 2) (ax N1 2)) (ax N2 0)))) P) :- !,
  F = imp C (imp D B), N1 is N + 1, N2 is N + 2,
  prove [pr F N|Todo] S N1 G GI M P.
left (imp (or C D) B) I Todo S N G GI M
     (cut (imp C B) (impr M (impl I (orr 1 (ax N 2)) (ax N1 0)))
       (cut (imp D B) (impr M (impl I (orr 1 (ax N1 3)) (ax N2 0))) P)) :- !,
  N1 is N + 1, N2 is N + 2,
  prove [pr (imp C B) N, pr (imp D B) N1|Todo] S N2 G GI M P.
left (imp (imp C D) B) I Todo (st As Ws Is Ds) N G GI M P :-
  prove Todo (st As Ws [ii C D B I|Is] Ds) N G GI M P.

% [fire Ws I M N Todo Todo1 N1 P1 P]: the atom at I meets the waiting
% implications Ws: P applies them (left rule of [->], premise closed by
% the atom) and continues with P1.
pred fire i:list waiting, i:int, i:int, i:int, i:list (pair fm int), o:list (pair fm int), o:int, o:pf, o:pf.
fire [] _ _ N Todo Todo N P P.
fire [wait _ B J|Ws] I M N Todo Todo1 N1 P1 (impl J (ax I M) P) :-
  N0 is N + 1, fire Ws I M N0 [pr B N|Todo] Todo1 N1 P1 P.

pred right i:fm, i:int, i:state, i:int, i:int, o:pf.
right tt GI _ _ _ (topr GI) :- !.
right (at K) GI (st As _ _ _) _ _ (ax J GI) :- known K As J, !.
right (and A B) GI S N M (andr GI P Q) :- !,
  M1 is M + 1, prove [] S N A M M1 P, prove [] S N B M M1 Q.
right (imp A B) GI S N _M (impr GI P) :- !,
  N1 is N + 1, prove [pr A N] S N1 B 0 1 P.
right G GI S N M P :- step, choose G GI S N M P.

% [known K As J]: the atom K is the hypothesis J (As: pairs code, index).
pred known i:int, i:list (pair int int), o:int.
known K [pr K J|_] J :- !.
known K [_|As] J :- known K As J.

% [pick L X R]: X is an element of L, R the others (all choices).
pred pick i:list A, o:A, o:list A.
pick [X|L] X L.
pick [Y|L] X [Y|R] :- pick L X R.

% The rules that are not invertible: right rule of [\/], left rule of
% [(C -> D) -> B], and the split of a decidable atom ([p \/ ~ p], a left
% rule of [\/] used only when needed).
pred choose i:fm, i:int, i:state, i:int, i:int, o:pf.
choose (or A B) GI S N M (orr GI P) :-
  M1 is M + 1, M2 is M + 2, (prove [] S N A M M2 P ; prove [] S N B M1 M2 P).
choose G GI (st As Ws Is Ds) N M
       (cut (imp D B) (impr M (impl I (impr 1 (ax N 0)) (ax N1 0))) (impl I P Q)) :-
  pick Is (ii C D B I) Is1,
  N1 is N + 1, N2 is N + 2, M1 is M + 1,
  prove [pr (imp D B) N] (st As Ws Is1 Ds) N1 (imp C D) M M1 P,
  prove [pr B N1] (st As Ws Is1 Ds) N2 G GI M Q.
choose G GI (st As Ws Is Ds) N M (orl J P Q) :-
  pick Ds (pr K J) Ds1, not (known K As _),
  N1 is N + 1,
  prove [pr (at K) N] (st As Ws Is Ds1) N1 G GI M P,
  prove [pr (imp (at K) ff) N] (st As Ws Is Ds1) N1 G GI M Q.

% [dec-hyps Ks J Ds]: the decidable atoms Ks, their hypotheses from J on.
pred dec-hyps i:list int, i:int, o:list (pair int int).
dec-hyps [] _ [].
dec-hyps [K|Ks] J [pr K J|Ds] :- J1 is J + 1, dec-hyps Ks J1 Ds.

% [imeson-failed]: the failure message (time limit, budget, or no proof).
pred imeson-failed.
imeson-failed :- deadline D, gettimeofday T, T > D, !, coq.ltac.fail _ "imeson: time limit reached".
imeson-failed :- new_int N, budget-limit L, N > L, !,
  the-settings (settings _ _ _ _ B _),
  coq.ltac.fail _ "imeson: search budget exhausted, budget" B.
imeson-failed :- coq.ltac.fail _ "imeson: no intuitionistic proof found".

solve (goal _ _ _ _ Args as Goal) GL :- with-tags Args [] (solve-goal Goal GL).

pred solve-goal i:goal, o:list sealed-goal.
solve-goal (goal Ctx _ G _ _ as Goal) GL :-
  reify-goal Ctx G F Env Benv Ps Bs Xs,
  dec-atoms 0 Ps PKs PWs,
  dec-atoms 1 {std.map Bs (b\ t\ t = {{ is_true lp:b }})} BKs BWs,
  std.append PKs BKs Ks, std.append PWs BWs Ws, all-dec Ws W,
  std.map Ks nat KTs, rocq-seq {{ nat }} KTs DsT,
  coq.reduction.vm.norm {{ flat false lp:F }} _ FF, read-fm FF G0,
  dec-hyps Ks 0 Ds, std.length Ks N,
  budget-init L,
  if (budget-limit L => prove [] (st [] [] [] Ds) N G0 0 1 Pf) true
     (budget-limit L => imeson-failed),
  pf->term Pf PfT,
  coq.mk-app {{ imeson_sound lp:Env lp:Benv lp:DsT lp:W lp:F lp:PfT _ }} Xs Proof,
  refine Proof Goal GL.

}}.

(* [imeson tags]: the tags of [meson] (Meson.v). *)
Ltac imeson_close m := intros; m; vm_compute; reflexivity.
Tactic Notation "imeson" ident_list(t) := imeson_close ltac:(elpi imeson ltac_string_list:(t)).
Tactic Notation "imeson" ident_list(t) integer(n) ident_list(t2) :=
  imeson_close ltac:(elpi imeson ltac_string_list:(t) ltac_int:(n) ltac_string_list:(t2)).
Tactic Notation "imeson" ident_list(t) integer(n) ident_list(t2) integer(n2) ident_list(t3) :=
  imeson_close ltac:(elpi imeson ltac_string_list:(t) ltac_int:(n) ltac_string_list:(t2)
    ltac_int:(n2) ltac_string_list:(t3)).
