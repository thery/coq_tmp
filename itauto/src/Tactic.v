(* The tactic [itp tac]: the goal and its Prop hypotheses are read into a
   table (Elpi), the proved solver runs on it ([vm_compute]); when it is
   stuck, its leaf gives a clause on the atoms that [tac] may prove: the
   clause is added as a hypothesis and the solver runs again (itauto,
   cdcl.ml, the theory loop; here without the minimisation of the
   clause).  Nothing of the Elpi side is trusted: the final proof is
   [solve_sound] with a [vm_cast] checked by the kernel. *)

From elpi Require Import elpi.
From mathcomp Require Import boot.
From ItautoMC Require Import Form Lit Solver.

(* A clause of a leaf, to be proved by the theory. *)
Definition itp_clause (P : Prop) := P.

(* The goal F, to be proved as node N of table T ([solve_sound]); a marker
   so that the final check of F against the meaning of the table is done
   by the virtual machine, not by the default conversion (which recomputes
   shared nodes). *)
Definition itp_goal (E : seq Prop) (BE : seq bool) (T : seq node) (N : nat) (F : Prop) := F.

Lemma itp_use E BE T N F : itp_goal E BE T N F -> F.
Proof. by []. Qed.

Elpi Tactic itp.
Elpi Accumulate lp:{{

% ------------------------------------------------------------ the table

% The reading state: the Prop atoms, the bool atoms, the nodes (each
% with its number, last first) and their counts.
kind st type.
type st list (pair term int) -> int -> list (pair term int) -> int ->
        list (pair term int) -> int -> st.

pred nat->term i:int, o:term.
nat->term 0 {{ 0 }} :- !.
nat->term N {{ S lp:T }} :- M is N - 1, nat->term M T.

pred seqnat i:list int, o:term.
seqnat [] {{ @nil nat }}.
seqnat [I|Is] {{ @cons nat lp:T lp:Ts }} :- nat->term I T, seqnat Is Ts.

% [add K L S0 I S]: I is the number of K in the association list L of S0
% (added when new).
pred add-node i:term, i:st, o:int, o:st.
add-node N (st _ _ _ _ Ns _ as S) I S :- std.lookup Ns N I, !.
add-node N (st A NA B NB Ns NN) NN (st A NA B NB [pr N NN|Ns] NN1) :- NN1 is NN + 1.

pred add-atom i:term, i:st, o:int, o:st.
add-atom T (st A _ _ _ _ _ as S) I S1 :- std.lookup A T K, !,
  nat->term K KT, add-node {{ NAt lp:KT }} S I S1.
add-atom T (st A NA B NB Ns NN) I S1 :- NA1 is NA + 1, nat->term NA KT,
  add-node {{ NAt lp:KT }} (st [pr T NA|A] NA1 B NB Ns NN) I S1.

pred add-batom i:term, i:st, o:int, o:st.
add-batom T (st _ _ B _ _ _ as S) I S1 :- std.lookup B T K, !,
  nat->term K KT, add-node {{ NB lp:KT }} S I S1.
add-batom T (st A NA B NB Ns NN) I S1 :- NB1 is NB + 1, nat->term NB KT,
  add-node {{ NB lp:KT }} (st A NA [pr T NB|B] NB1 Ns NN) I S1.

pred is-prop i:term.
is-prop A :- coq.typecheck A S ok, coq.unify-eq S {{ Prop }} ok.

% The conjuncts, disjuncts, premises of a right-nested formula.
pred conjs i:term, o:list term.
conjs {{ lp:A /\ lp:B }} [A|L] :- !, conjs B L.
conjs A [A].
pred disjs i:term, o:list term.
disjs {{ lp:A \/ lp:B }} [A|L] :- !, disjs B L.
disjs A [A].
pred prems i:term, o:list term, o:term.
prems (prod _ A (_\ B)) [A|L] C :- is-prop A, !, prems B L C.
prems C [] C.

pred rfs i:list term, i:st, o:list int, o:st.
rfs [] S [] S.
rfs [A|As] S0 [I|Is] S :- rf A S0 I S1, rfs As S1 Is S.

% [rf A S0 I S]: node I of the table means A.
pred rf i:term, i:st, o:int, o:st.
rf {{ False }} S0 I S :- !, add-node {{ NFF }} S0 I S.
rf {{ True }} S0 I S :- !, add-node {{ NAnd [::] }} S0 I S.
rf {{ ~ lp:A }} S0 I S :- !, rf A S0 J S1, rf {{ False }} S1 F S2,
  seqnat [J] L, nat->term F FT, add-node {{ NImp lp:L lp:FT }} S2 I S.
rf {{ lp:A /\ lp:B }} S0 I S :- !, conjs {{ lp:A /\ lp:B }} As, rfs As S0 Is S1,
  seqnat Is L, add-node {{ NAnd lp:L }} S1 I S.
rf {{ lp:A \/ lp:B }} S0 I S :- !, disjs {{ lp:A \/ lp:B }} As, rfs As S0 Is S1,
  seqnat Is L, add-node {{ NOr lp:L }} S1 I S.
rf (prod N A (_\ B)) S0 I S :- is-prop A, !, prems (prod N A (_\ B)) As C,
  rfs As S0 Is S1, rf C S1 J S2, seqnat Is L, nat->term J JT,
  add-node {{ NImp lp:L lp:JT }} S2 I S.
rf {{ is_true lp:B }} S0 I S :- !, add-batom B S0 I S.
rf A S0 I S :- add-atom A S0 I S.

% The list of the keys of an association list, by increasing number.
pred keys i:list (pair term int), o:list term.
keys L Ks :- std.map {std.rev L} fst Ks.

pred seqof i:term, i:list term, o:term.
seqof Ty [] {{ @nil lp:Ty }}.
seqof Ty [T|Ts] {{ @cons lp:Ty lp:T lp:R }} :- seqof Ty Ts R.

% ------------------------------------------------------- the clause of a leaf

% The elements of a Rocq list.
pred elems i:term, o:list term.
elems {{ @nil _ }} [] :- !.
elems {{ @cons _ lp:X lp:Xs }} [X|R] :- elems Xs R.

pred term->nat i:term, o:int.
term->nat {{ 0 }} 0 :- !.
term->nat {{ S lp:T }} N :- term->nat T M, N is M + 1.

% [atom-of E BE T L P]: P is the atom of the literal L (a Prop atom or
% [is_true b]), E, BE and T the Prop atoms, bool atoms and nodes.
pred atom-of i:list term, i:list term, i:list term, i:term, o:term.
atom-of E BE T L P :- (L = {{ Pos lp:IT }} ; L = {{ Neg lp:IT }}), !,
  term->nat IT I, std.nth I T N,
  if (N = {{ NAt lp:KT }}) (term->nat KT K, std.nth K E P)
     (N = {{ NB lp:KT }}, term->nat KT K, std.nth K BE Bo, P = {{ is_true lp:Bo }}).

pred lits i:term, o:list term.
lits {{ [::] }} [] :- !.
lits {{ lp:L :: lp:Ls }} [L|R] :- lits Ls R.

pred is-neg i:term.
is-neg {{ Neg _ }}.

pred ors i:list term, o:term.
ors [] {{ False }}.
ors [P] P :- !.
ors [P|Ps] {{ lp:P \/ lp:R }} :- ors Ps R.

pred imps i:list term, i:term, o:term.
imps [] C C.
imps [P|Ps] C {{ lp:P -> lp:R }} :- imps Ps C R.

% The clause of a leaf: the atoms of the negative literals as premises,
% the disjunction of the others as conclusion.
pred leaf-clause i:list term, i:list term, i:list term, i:term, o:term.
leaf-clause E BE T L C :-
  lits L Ls, std.partition Ls is-neg Ns Ps,
  std.map Ns (atom-of E BE T) NAs, std.map Ps (atom-of E BE T) PAs,
  ors PAs D, imps NAs D C.

% ------------------------------------------------------------- the tactic

% [itp]: the goal (without its marker) and its Prop hypotheses read into
% a table: the goal becomes [itp_goal E BE T N F].
solve (goal Ctx _ Ty0 _ [str "read"] as G) GL :- !,
  (Ty0 = {{ itp_goal _ _ _ _ lp:Ty }}, ! ; Ty = Ty0),
  std.filter Ctx (d\ sigma X T\ d = decl X _ T, is-prop T) Ds,
  std.rev Ds RDs,
  std.map RDs (d\ h\ sigma T\ d = decl h _ T) Hs,
  std.map RDs (d\ t\ sigma X\ d = decl X _ t) As,
  imps As Ty F,
  rf F (st [] 0 [] 0 [] 0) N S,
  S = st A _ B _ Ns _,
  seqof {{ Prop }} {keys A} E, seqof {{ bool }} {keys B} BE,
  seqof {{ node }} {keys Ns} T, nat->term N NT,
  coq.mk-app {{ @itp_use lp:E lp:BE lp:T lp:NT lp:F _ }} Hs P,
  refine P G GL.

% A stuck solver: its leaf gives a clause for the theory.
solve (goal Ctx _ {{ itp_goal lp:E lp:BE lp:T lp:NT _ }} _ [str "leaf"] as G) GL :- !,
  coq.reduction.vm.norm {{ solve lp:T lp:NT }} {{ result }} R,
  if (R = {{ Stuck lp:L }})
     (elems E El, elems BE BEl, elems T Tl, leaf-clause El BEl Tl L C,
      if (std.exists Ctx (d\ sigma X\ d = decl X _ C))
         (coq.error "itp: the theory gave nothing new for the clause" {coq.term->string C})
         (refine {{ (fun h : lp:C => _) (_ : itp_clause lp:C) }} G GL))
     (if (R = {{ OutOfFuel }}) (coq.error "itp: out of fuel")
         (coq.error "itp: internal error (valid but not closed)")).

}}.

(* [itp tac]: the solver, [tac] proving the clauses of its leaves. *)
Ltac itp_close e be t n :=
  vm_cast_no_check (@solve_sound e be t n (@erefl result (Valid [::]) <: solve t n = Valid [::])).
(* A leaf clause [A1 -> .. -> An -> B1 \/ .. \/ Bk]: [tac] on the whole
   goal, or on one of the Bi, or on False. *)
Ltac itp_leaf tac :=
  first [ tac
        | lazymatch goal with |- _ \/ _ => first [left; tac | right; itp_leaf tac] end
        | exfalso; tac ].

Ltac itp_try_close :=
  lazymatch goal with |- itp_goal ?e ?be ?t ?n _ => itp_close e be t n end.

Ltac itp_dispatch tac loop :=
  lazymatch goal with
  | |- itp_clause _ => unfold itp_clause; intros; itp_leaf tac
  | _ => loop
  end.
Tactic Notation "itp" tactic(tac) :=
  let rec loop :=
    elpi itp read; first [itp_try_close | elpi itp leaf; itp_dispatch tac loop] in
  loop.
Tactic Notation "itp" := itp fail.
