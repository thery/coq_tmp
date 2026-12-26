(* The tactic [itp tac].  This file contains the Elpi reader, which turns
   the goal and its Prop hypotheses into a table, the Elpi code that turns
   the leaf of a stuck search into a clause, and the Ltac loop: the proved
   solver runs on the table (in the VM); when it is stuck, the clause of
   its leaf is proved by [tac], made smaller by keeping only the premises
   the proof uses (theory.elpi), added as a hypothesis, and the loop
   starts again (itauto, cdcl.ml, the theory loop).  Nothing of the Elpi
   side is trusted: the final proof is [solve_sound], checked by the
   kernel. *)

From elpi Require Import elpi.
From Corelib Require Import BinNums.
From mathcomp Require Import boot.
From ItautoMC Require Import Form Lit Num NumInt Solver BoolForm.
From ItautoMC Extra Dependency "theory.elpi" as theory_elpi.

(* The solver on the machine-integer keys of NumInt.v. *)
Module ISolver := Make IntNum.
Import ISolver.

(* A marker for the clause of a leaf, to be proved by the theory, and for
   the clauses already proved (hypotheses [itp_clause C]). *)
Definition itp_clause (P : Prop) := P.

(* The goal F, to be proved as node N of table T ([solve_sound]); a marker
   so that the final check of F against the meaning of the table is done
   by the virtual machine, not by the default conversion (which recomputes
   shared nodes). *)
Definition itp_goal (E : seq Prop) (BE : seq bool) (T : seq node) (N : nat) (F : Prop) := F.

(* Proving the marked goal proves the goal. *)
Lemma itp_use E BE T N F : itp_goal E BE T N F -> F.
Proof. by []. Qed.

Elpi Tactic itp.
Elpi Accumulate lp:{{

% ------------------------------------------------------------ Rocq data

% [pos->term N T]: T is the Rocq positive N (N > 0), and back.
pred pos->term i:int, o:term.
pos->term 1 {{ xH }} :- !.
pos->term N {{ xO lp:T }} :- 0 is N mod 2, !, M is N div 2, pos->term M T.
pos->term N {{ xI lp:T }} :- M is N div 2, pos->term M T.
pred term->pos i:term, o:int.
term->pos {{ xH }} 1.
term->pos {{ xO lp:T }} N :- term->pos T M, N is 2 * M.
term->pos {{ xI lp:T }} N :- term->pos T M, N is 2 * M + 1.

% [nat->term N T]: T is the Rocq nat N, written in binary from 1 on
% ([nat_of_bin]): the table holds hundreds of numbers, and the unary
% ones made most of its size (and of the time to send it to Rocq).
pred nat->term i:int, o:term.
nat->term 0 {{ 0 }} :- !.
nat->term N {{ nat_of_bin (Npos lp:P) }} :- pos->term N P.

% [term->nat T N]: N is the Rocq nat T (unary or binary).
pred term->nat i:term, o:int.
term->nat {{ 0 }} 0 :- !.
term->nat {{ nat_of_bin (Npos lp:P) }} N :- !, term->pos P N.
term->nat {{ S lp:T }} N :- term->nat T M, N is M + 1.

% [seqof Ty L T]: T is the Rocq list of type [seq Ty] with elements L.
pred seqof i:term, i:list term, o:term.
seqof Ty [] {{ @nil lp:Ty }}.
seqof Ty [T|Ts] {{ @cons lp:Ty lp:T lp:R }} :- seqof Ty Ts R.

% [seqnat Is T]: T is the Rocq [seq nat] of the numbers Is.
pred seqnat i:list int, o:term.
seqnat Is T :- std.map Is nat->term Ts, seqof {{ nat }} Ts T.

% [elems T L]: L are the elements of the Rocq list T.
pred elems i:term, o:list term.
elems {{ @nil _ }} [] :- !.
elems {{ @cons _ lp:X lp:Xs }} [X|R] :- elems Xs R.

% [mk-or Ps D]: D is the disjunction of Ps (False when empty).
pred mk-or i:list term, o:term.
mk-or [] {{ False }}.
mk-or [P] P :- !.
mk-or [P|Ps] {{ lp:P \/ lp:R }} :- mk-or Ps R.

% [mk-imp Ps C F]: F is [P1 -> .. -> Pn -> C].
pred mk-imp i:list term, i:term, o:term.
mk-imp [] C C.
mk-imp [P|Ps] C {{ lp:P -> lp:R }} :- mk-imp Ps C R.

% ------------------------------------------------------------ the table

% The nodes while reading, numbers as Elpi integers (compared in one step,
% unlike the Rocq numbers): one constructor per constructor of [node].
kind nd type.
type at int -> nd.
type b int -> nd.
type ff nd.
type and list int -> nd.
type or list int -> nd.
type imp list int -> int -> nd.

% [nd->term Nd T]: T is the Rocq node of Nd.
pred nd->term i:nd, o:term.
nd->term (at K) {{ NAt lp:T }} :- nat->term K T.
nd->term (b K) {{ NB lp:T }} :- nat->term K T.
nd->term ff {{ NFF }}.
nd->term (and Is) {{ NAnd lp:L }} :- seqnat Is L.
nd->term (or Is) {{ NOr lp:L }} :- seqnat Is L.
nd->term (imp Is J) {{ NImp lp:L lp:T }} :- seqnat Is L, nat->term J T.

% The reading state: the Prop atoms and the bool atoms, each an
% association list (atom, number), last first, with its size (atoms are
% compared up to unification); the nodes, a map from the nodes, printed
% as strings, to their numbers (Elpi's built-in string maps; [std.map]
% with [cmp_term] on the nodes took twice as long), with the list of the
% nodes, last first, and its size.
kind st type.
type st list (pair term int) -> int -> list (pair term int) -> int ->
        std.string.map int -> list nd -> int -> st.

% [empty-st S]: S is the state with nothing read.
pred empty-st o:st.
empty-st (st [] 0 [] 0 M [] 0) :- std.string.map.empty M.

% [number-of K L N I L1 N1]: I is the number of K in the association
% list L of size N; L1 and N1 are L and N after adding K when new.
pred number-of i:term, i:list (pair term int), i:int,
               o:int, o:list (pair term int), o:int.
number-of K L N I L N :- std.lookup L K I, !.
number-of K L N N [pr K N|L] N1 :- N1 is N + 1.

% [add-node Nd S0 I S]: I is the number of node Nd.
pred add-node i:nd, i:st, o:int, o:st.
add-node Nd (st A NA B NB M Ns NN) I S :-
  std.any->string Nd Key,
  if (std.string.map.find Key M J) (I = J, S = st A NA B NB M Ns NN)
     (I = NN, NN1 is NN + 1, std.string.map.add Key NN M M1,
      S = st A NA B NB M1 [Nd|Ns] NN1).

% [add-atom P S0 I S]: I is the number of the node of the Prop atom P.
pred add-atom i:term, i:st, o:int, o:st.
add-atom P (st A NA B NB M Ns NN) I S :-
  number-of P A NA K A1 NA1, add-node (at K) (st A1 NA1 B NB M Ns NN) I S.

% [add-batom Bo S0 I S]: I is the number of the node of the bool atom Bo.
pred add-batom i:term, i:st, o:int, o:st.
add-batom Bo (st A NA B NB M Ns NN) I S :-
  number-of Bo B NB K B1 NB1, add-node (b K) (st A NA B1 NB1 M Ns NN) I S.

% [is-prop A]: A is a proposition.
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

% [rf A S0 I S]: node I of the table means A.
pred rf i:term, i:st, o:int, o:st.
rf {{ False }} S0 I S :- !, add-node ff S0 I S.
rf {{ itp_clause lp:A }} S0 I S :- !, rf A S0 I S.
rf {{ True }} S0 I S :- !, add-node (and []) S0 I S.
rf {{ ~ lp:A }} S0 I S :- !, rf A S0 J S1, rf {{ False }} S1 F S2,
  add-node (imp [J] F) S2 I S.
rf {{ lp:A /\ lp:B }} S0 I S :- !, conjs {{ lp:A /\ lp:B }} As, rfs As S0 Is S1,
  add-node (and Is) S1 I S.
rf {{ lp:A \/ lp:B }} S0 I S :- !, disjs {{ lp:A \/ lp:B }} As, rfs As S0 Is S1,
  add-node (or Is) S1 I S.
rf (prod N A (_\ B)) S0 I S :- is-prop A, !, prems (prod N A (_\ B)) As C,
  rfs As S0 Is S1, rf C S1 J S2, add-node (imp Is J) S2 I S.
rf {{ is_true lp:B }} S0 I S :- !, add-batom B S0 I S.
rf A S0 I S :- add-atom A S0 I S.

% [rfs As S0 Is S]: nodes Is of the table mean As.
pred rfs i:list term, i:st, o:list int, o:st.
rfs [] S [] S.
rfs [A|As] S0 [I|Is] S :- rf A S0 I S1, rfs As S1 Is S.

% [keys L Ks]: Ks are the keys of the association list L, by increasing
% number.
pred keys i:list (pair term int), o:list term.
keys L Ks :- std.map {std.rev L} fst Ks.

% ------------------------------------------------------- the clause of a leaf

% [atom-of E BE T L P]: P is the atom of the literal L (a Prop atom or
% [is_true b]), E, BE and T the Prop atoms, bool atoms and nodes.
pred atom-of i:list term, i:list term, i:list term, i:term, o:term.
atom-of E BE T L P :- (L = {{ Pos lp:IT }} ; L = {{ Neg lp:IT }}), !,
  term->nat IT I, std.nth I T N,
  if (N = {{ NAt lp:KT }}) (term->nat KT K, std.nth K E P)
     (N = {{ NB lp:KT }}, term->nat KT K, std.nth K BE Bo, P = {{ is_true lp:Bo }}).

% [is-neg L]: L is a negative literal.
pred is-neg i:term.
is-neg {{ Neg _ }}.

% [leaf-atoms E BE T L NAs PAs]: the clause of the leaf L has the atoms
% NAs of its negative literals as premises, the disjunction of the atoms
% PAs of the others as conclusion.
pred leaf-atoms i:list term, i:list term, i:list term, i:term, o:list term, o:list term.
leaf-atoms E BE T L NAs PAs :-
  elems L Ls, std.partition Ls is-neg Ns Ps,
  std.map Ns (atom-of E BE T) NAs, std.map Ps (atom-of E BE T) PAs.

}}.
Elpi Accumulate File theory_elpi.
Elpi Accumulate lp:{{

% ------------------------------------------------------------- the tactic

% [drop-hyps F As G K]: F is [A1 -> .. -> Ak -> G] where A1 .. Ak are
% the first types of As (the formula of the previous [itp read], whose
% hypotheses are still in the context).
pred drop-hyps i:term, i:list term, o:term, o:int.
drop-hyps (prod _ A (_\ B)) [A|As] G K :- !, drop-hyps B As G K1, K is K1 + 1.
drop-hyps G _ G 0.

% [lams F K P Q]: Q is [fun (a1 : A1) .. (ak : Ak) => P], F being
% [A1 -> .. -> Ak -> _].
pred lams i:term, i:int, i:term, o:term.
lams _ 0 P P :- !.
lams (prod N A (_\ B)) K P (fun N A (_\ Q)) :- K1 is K - 1, lams B K1 P Q.

% [elpi itp read]: the goal (without its marker) and its Prop hypotheses
% read into a table: the goal becomes [itp_goal E BE T N F].  After a
% leaf, the goal is the marked formula of the previous read: its
% hypotheses are dropped from it (they are read again from the context).
% The step is not type-checked here (the term is well typed by
% construction, and the kernel checks it at Qed): type-checking the
% table costs more than reading.
solve (goal Ctx _ Ty0 _ [str "read"] as G) GL :- !,
  std.filter Ctx (d\ sigma X T\ d = decl X _ T, is-prop T) Ds,
  std.rev Ds RDs,
  std.map RDs (d\ h\ sigma T\ d = decl h _ T) Hs,
  std.map RDs (d\ t\ sigma X\ d = decl X _ t) As,
  (Ty0 = {{ itp_goal _ _ _ _ lp:Old }}, !, drop-hyps Old As Ty K ; Ty = Ty0, K = 0),
  mk-imp As Ty F,
  empty-st S0, rf F S0 N S,
  S = st A _ B _ _ Ns _,
  seqof {{ Prop }} {keys A} E, seqof {{ bool }} {keys B} BE,
  std.map {std.rev Ns} nd->term NTs, seqof {{ node }} NTs T, nat->term N NT,
  % the new goal X, declared with an unknown type then given its type
  coq.typecheck X XT ok, XT = {{ itp_goal lp:E lp:BE lp:T lp:NT lp:F }},
  coq.mk-app {{ @itp_use lp:E lp:BE lp:T lp:NT lp:F lp:X }} Hs P0,
  (Ty0 = {{ itp_goal _ _ _ _ lp:Old }}, !, lams Old K P0 P ; P = P0),
  refine.no_check P G GL.

% [elpi itp leaf ltac_tactic:(tac)]: the solver is stuck; the clause of
% its leaf, made smaller by the theory step (theory.elpi), is proved by
% tac and becomes a hypothesis [h : itp_clause C] of the goal: the new
% goal X, declared under h, then [(fun h => X) Q], not type-checked
% again (the kernel checks it at Qed).  With [Set Itp Trace], each such
% clause is printed.
solve (goal Ctx _ ({{ itp_goal lp:E lp:BE lp:T lp:NT _ }} as Ty) _ [str "leaf", tac Tac] as G) GL :- !,
  coq.reduction.vm.norm {{ solve lp:T lp:NT }} {{ result nat }} R,
  if (R = {{ Stuck lp:L }})
     (elems E El, elems BE BEl, elems T Tl, leaf-atoms El BEl Tl L NAs PAs,
      std.assert! (theory Tac NAs PAs C Q) "itp: the theory proves no clause of the leaf",
      if (coq.option.get ["Itp", "Trace"] (coq.option.bool tt))
         (coq.say "itp: theory clause" {coq.term->string C}) true,
      if (std.exists Ctx (d\ sigma X\ d = decl X _ {{ itp_clause lp:C }}))
         (coq.error "itp: the theory gave nothing new for the clause" {coq.term->string C})
         (HT = {{ itp_clause lp:C }},
          (@pi-decl `h` HT h\ coq.typecheck (X h) Ty ok),
          refine.no_check (app [fun `h` HT X, Q]) G GL))
     (if (R = {{ OutOfFuel }}) (coq.error "itp: out of fuel")
         (coq.error "itp: internal error (valid but not closed)")).

}}.

(* [Set Itp Trace] prints each clause proved by the theory. *)
Elpi Query lp:{{ coq.option.add ["Itp", "Trace"] (coq.option.bool ff) ff }}.

(* Proves [itp_goal E BE T N F] by [solve_sound]: the cast runs [solve T N]
   in the VM (and fails unless it gives [Valid [::]]); at Qed the kernel
   checks, also in the VM, that F is the meaning of node N. *)
Ltac itp_close :=
  lazymatch goal with |- itp_goal ?e ?be ?t ?n _ =>
    vm_cast_no_check
      (@solve_sound e be t n (@erefl (result nat) (Valid [::]) <: solve t n = Valid [::]))
  end.

(* The clauses of the earlier leaves cleared, before a new leaf clause is
   given to the theory: they hold nothing new for it, and a theory such as
   lia would split on each disjunction (on cases4 of bench/Goals.v it ran
   out of memory). *)
Ltac itp_clear := repeat match goal with H : itp_clause _ |- _ => clear H end.

(* [itp tac]: add the facts of the boolean operators (BoolForm.v); read
   the goal; close it by the solver, or else add the clause of the leaf,
   proved by [tac] (on the clause, the earlier clauses cleared and the
   premises introduced), and start again. *)
Tactic Notation "itp" tactic(tac) :=
  elpi itp_bool;
  let rec loop :=
    elpi itp read;
    first [ itp_close
          | elpi itp leaf ltac_tactic:(itp_clear; intros; tac); loop ] in
  loop.

(* [itp]: the solver alone. *)
Tactic Notation "itp" := itp fail.
