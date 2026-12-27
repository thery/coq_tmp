(* The tactic [mitauto tac].  This file contains the Elpi reader, which turns
   the goal and its Prop hypotheses into a table, the Elpi code that turns
   the leaf of a stuck search into atoms for the theory, and the theory
   loop: the proved solver runs on the table (in the VM); when it is
   stuck, the clause of its leaf is proved by [tac], made smaller by
   keeping only the premises the proof uses (theory.elpi), added to the
   table as a premise of the goal, and the solver runs again (itauto,
   cdcl.ml, the theory loop).  The whole loop is one Elpi call: the goal
   is read once.  Nothing of the Elpi side is trusted: the final proof is
   [solve_sound], checked by the kernel. *)

From elpi Require Import elpi.
From Corelib Require Import BinNums.
From mathcomp Require Import boot.
From ItautoMC Require Import Form Lit Num NumInt Solver BoolForm.
From ItautoMC Require Export Dec.
From ItautoMC Extra Dependency "util.elpi" as util_elpi.
From ItautoMC Extra Dependency "theory.elpi" as theory_elpi.
From ItautoMC Extra Dependency "bool.elpi" as bool_elpi.
From ItautoMC Extra Dependency "dec.elpi" as dec_elpi.

(* The solver on the machine-integer keys of NumInt.v. *)
Module ISolver := Make IntNum.
Import ISolver.

(* The goal F, to be proved as node N of table T ([solve_sound]); a marker
   so that the final check of F against the meaning of the table is done
   by the virtual machine, not by the default conversion (which recomputes
   shared nodes). *)
Definition itp_goal (E : seq Prop) (BE : seq bool) (T : seq node) (N : nat) (F : Prop) := F.

(* Proving the marked goal proves the goal. *)
Lemma itp_use E BE T N F : itp_goal E BE T N F -> F.
Proof. by []. Qed.

Elpi Tactic mitauto.
Elpi Accumulate File util_elpi.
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

% [is-prop A]: A is a proposition.  The connectives, [is_true] and
% the equalities are recognised by their head, without type-checking A
% (1 ms per premise of sat5_7_1, 40 premises read twice).
pred is-prop i:term.
is-prop {{ _ \/ _ }} :- !.
is-prop {{ _ /\ _ }} :- !.
is-prop {{ ~ _ }} :- !.
is-prop {{ _ <-> _ }} :- !.
is-prop {{ is_true _ }} :- !.
is-prop {{ @eq _ _ _ }} :- !.
is-prop {{ True }} :- !.
is-prop {{ False }} :- !.
is-prop A :- coq.typecheck A S ok, coq.unify-eq S {{ Prop }} ok.

% The conjuncts, disjuncts, premises of a right-nested formula.
pred conjs i:term, o:list term.
conjs {{ lp:A /\ lp:B }} [A|L] :- !, conjs B L.
conjs A [A].
pred disjs i:term, o:list term.
disjs {{ lp:A \/ lp:B }} [A|L] :- !, disjs B L.
disjs A [A].
% [prems F As C]: F is [A1 -> .. -> An -> C], the premises taken through
% the products and through a last [~ A], read as [A -> False] (itauto takes
% all the premises at once after [unfold not], Formula.v intro_impl): a
% goal [~ A] gives the premise A and the goal False, so the search on it
% may reason by cases.
pred prems i:term, o:list term, o:term.
prems (prod _ A (_\ B)) [A|L] C :- is-prop A, !, prems B L C.
prems {{ ~ lp:A }} [A] {{ False }} :- !.
prems C [] C.

% [rf A S0 I S]: node I of the table means A.
pred rf i:term, i:st, o:int, o:st.
rf {{ False }} S0 I S :- !, add-node ff S0 I S.
rf {{ True }} S0 I S :- !, add-node (and []) S0 I S.
rf {{ ~ lp:A }} S0 I S :- !, rf A S0 J S1, rf {{ False }} S1 F S2,
  add-node (imp [J] F) S2 I S.
% [A <-> B] is read as [(A -> B) /\ (B -> A)], the meaning of [iff] (itauto,
% Formula.v to_formula, case IFF).
rf {{ lp:A <-> lp:B }} S0 I S :- !, rf A S0 J S1, rf B S1 K S2,
  add-node (imp [J] K) S2 I1 S3, add-node (imp [K] J) S3 I2 S4,
  add-node (and [I1, I2]) S4 I S.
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
% PAs of the others as conclusion.  The booleans of decidable atoms
% (Dec.v) are left out: the leaf has the atom itself, which the facts of
% Dec.v give by propagation, and the theory only knows the atom.
pred leaf-atoms i:list term, i:list term, i:list term, i:term, o:list term, o:list term.
leaf-atoms E BE T L NAs PAs :-
  elems L Ls, std.partition Ls is-neg Ns Ps,
  std.map Ns (atom-of E BE T) NAs0, std.filter NAs0 (a\ not (dec-bool a)) NAs,
  std.map Ps (atom-of E BE T) PAs0, std.filter PAs0 (a\ not (dec-bool a)) PAs.

% [dec-bool A]: A is the boolean of a decidable atom.
pred dec-bool i:term.
dec-bool {{ is_true (mitauto_decide _) }}.

}}.
Elpi Accumulate File theory_elpi.
Elpi Accumulate File bool_elpi.
Elpi Accumulate File dec_elpi.
Elpi Accumulate lp:{{

% ------------------------------------------------------------- the tactic

% [read Ctx Ty Hs F Ps S N K]: the goal Ty and the Prop hypotheses of the
% context Ctx, with their boolean operators read as connectives (bool.elpi),
% as the formula F (the hypotheses as premises, Hs their proofs), read
% into the state S, F being node N; Ps are the premises of the goal read
% (the hypotheses moved into it by [itp_revert]); K is none when the
% conclusion of F is Ty, else the data to prove Ty from it ([tr-goal]).
pred read i:list prop, i:term, o:list term, o:term, o:list term, o:st, o:int,
          o:option back-data.
read Ctx Ty Hs F Ps S N K :-
  std.filter Ctx (d\ sigma X T\ d = decl X _ T, is-prop T) Ds,
  std.rev Ds RDs,
  std.map RDs (d\ h\ sigma T\ d = decl h _ T) Hs0,
  std.map RDs (d\ t\ sigma X\ d = decl X _ t) As0,
  tr-hyps As0 Hs0 As Hs, tr-goal Ty Ty1 Ps K,
  mk-imp As Ty1 F, empty-st S0, rf F S0 N S.

% [tr-hyps Ts Hs Ts' Hs']: the hypotheses Hs of types Ts, read by tr-hyp.
pred tr-hyps i:list term, i:list term, o:list term, o:list term.
tr-hyps [] [] [] [].
tr-hyps [T|Ts] [H|Hs] [T'|Ts'] [H'|Hs'] :- tr-hyp T H T' H', tr-hyps Ts Hs Ts' Hs'.

% [back K P Q]: Q proves the goal from P (K from [read]); P, which holds
% the table, is put in once the binders of [tr-back] are built.
pred back i:option back-data, i:term, o:term.
back none P P.
back (some D) P Q :- (pi p\ tr-back D p (K p)), Q = K P.

% [table S E BE T Ts]: E, BE and T are the Prop atoms, the bool atoms
% and the nodes of the state S as Rocq lists, Ts the nodes as a list.
pred table i:st, o:term, o:term, o:term, o:list term.
table (st A _ B _ _ Ns _) E BE T Ts :-
  seqof {{ Prop }} {keys A} E, seqof {{ bool }} {keys B} BE,
  std.map {std.rev Ns} nd->term Ts, seqof {{ node }} Ts T.

% [marked S N F Hs X P]: X is a new goal [itp_goal E BE T N F] on the
% table of S, and P proves F' from X when F is [H1 -> .. -> Hn -> F']
% (Hs: proofs of H1 .. Hn).  Not type-checked here (the term is well
% typed by construction, and the kernel checks it at Qed): type-checking
% the table costs more than reading.
pred marked i:st, i:int, i:term, i:list term, o:term, o:term.
marked S N F Hs X P :-
  table S E BE T _, nat->term N NT,
  coq.typecheck X {{ itp_goal lp:E lp:BE lp:T lp:NT lp:F }} ok,
  coq.mk-app {{ @itp_use lp:E lp:BE lp:T lp:NT lp:F lp:X }} Hs P.

% [elpi mitauto read]: the goal and its Prop hypotheses, with the facts of
% the decidable atoms ([read-facts]), read into a table: the goal becomes
% [itp_goal E BE T N F] (bench/dump.sh prints it).
solve (goal Ctx _ Ty _ [str "read"] as G) GL :- !,
  read-facts Ctx Ty Hs F _ S N K,
  marked S N F Hs _X P, back K P Q, refine.no_check Q G GL.

% [goal-node S N Ps J]: node N of the state S is [Ps -> J] (Ps empty
% when N is not an implication).
pred goal-node i:st, i:int, o:list int, o:int.
goal-node (st _ _ _ _ _ Ns NN) N Ps J :-
  K is NN - 1 - N, std.nth K Ns Nd, if (Nd = imp Ps J) true (Ps = [], J = N).

% [rounds Tac Hs S Ps J F CQs S' N' F' CQs']: the solver runs on the node
% [Ps -> J] of the table of S (meaning F); while it is stuck, the clause C
% of its leaf, proved by Tac with proof Q (theory.elpi), the premises Hs of
% the goal in its context ([theory-in]), becomes one more
% premise ([C -> F], pair [pr C Q] added to CQs) and the solver runs
% again (the table is not read again, only C is added).  At the end the
% solver proves node N' (meaning F') of the table of S'.
pred rounds i:ltac1-tactic, i:list term, i:st, i:list int, i:int, i:term, i:list (pair term term),
            o:st, o:int, o:term, o:list (pair term term).
rounds Tac Hs S Ps J F CQs S' N' F' CQs' :-
  goal-of Ps J S N S1, table S1 _ _ T Ts, nat->term N NT,
  coq.reduction.vm.norm {{ solve lp:T lp:NT }} {{ result nat }} R,
  if (R = {{ Valid [::] }}) (S' = S1, N' = N, F' = F, CQs' = CQs)
  (if (R = {{ Stuck lp:L }})
     (keys-of S1 El BEl, leaf-atoms El BEl Ts L NAs PAs,
      std.map CQs (cq\ d\ concl-of {fst cq} d) Ds,
      std.assert! (theory-in Hs Tac Ds NAs PAs C Q) "mitauto: the theory proves no clause of the leaf",
      if (coq.option.get ["Mitauto", "Trace"] (coq.option.bool tt))
         (coq.say "mitauto: theory clause" {coq.term->string C}) true,
      if (std.exists CQs (cq\ fst cq C))
         (coq.error "mitauto: the theory gave nothing new for the clause" {coq.term->string C}) true,
      rf C S1 I S2,
      rounds Tac Hs S2 [I|Ps] J {{ lp:C -> lp:F }} [pr C Q|CQs] S' N' F' CQs')
  (if (R = {{ OutOfFuel }}) (coq.error "mitauto: out of fuel")
      (coq.error "mitauto: internal error (valid but not closed)"))).

% [theory-in Hs T Ds As Ps C Q]: [theory T Ds As Ps C Q] run with the
% premises Hs of the goal as hypotheses of its context (the hypotheses
% moved into the goal by [itp_revert]: the theory may need them, lia on a
% leaf clause of tests/Suite.v), as they were before the move; each one
% its proof uses becomes a premise of C.  Not premises of the leaf given
% to [theory]: there, a clause whose conclusion comes back is made
% smaller ([shrink]) only by dropping leaf premises, which the
% hypotheses then had to replace (cases4: 3 -> 6 clauses).
pred theory-in i:list term, i:ltac1-tactic, i:list term, i:list term, i:list term,
                o:term, o:term.
theory-in [] T Ds As Ps C Q :- theory T Ds As Ps C Q.
theory-in [H|Hs] T Ds As Ps C Q :-
  (pi h\ decl h `H` H => theory-in Hs T Ds As Ps (C0 h) (Q0 h)),
  C0 = (_\ C1),
  if (Q0 = (_\ Q1)) (C = C1, Q = Q1) (C = {{ lp:H -> lp:C1 }}, Q = fun `H` H Q0).

% [goal-of Ps J S N S1]: N is the node [Ps -> J] (J when Ps is empty),
% added to S.
pred goal-of i:list int, i:int, i:st, o:int, o:st.
goal-of [] J S J S :- !.
goal-of Ps J S N S1 :- add-node (imp Ps J) S N S1.

% [keys-of S E BE]: the Prop atoms and the bool atoms of the state S.
pred keys-of i:st, o:list term, o:list term.
keys-of (st A _ B _ _ _ _) E BE :- keys A E, keys B BE.

% [read-facts Ctx Ty Args F Ps S N K]: as [read], then the facts of the
% decidable atoms of the table (dec.elpi) as one more premise D, read into
% the same table: F is [D -> F0] (F0 from [read], node [D :: Ps0 -> J]
% when F0 is node [Ps0 -> J]), Args the proofs of its premises.  The atoms
% are those the reader met, through every connective it reads.  Ps are
% the premises of F0, without D: the theory has no use for the facts
% (given to it, Nelson-Oppen took them in its clauses: no_f2 0.14 ->
% 0.35 s).
pred read-facts i:list prop, i:term, o:list term, o:term, o:list term, o:st, o:int,
                o:option back-data.
read-facts Ctx Ty Args F Ps S N K :-
  read Ctx Ty Hs F0 Ps S0 N0 K, keys-of S0 E _, dec-facts Ctx E Fs,
  if (Fs = []) (Args = Hs, F = F0, S = S0, N = N0)
     (conj-proofs Fs P D, rf D S0 Nd S1, goal-node S1 N0 Ps0 J,
      goal-of [Nd|Ps0] J S1 N S, F = {{ lp:D -> lp:F0 }}, Args = [P|Hs]).

% [elpi mitauto run ltac_tactic:(tac)]: read the goal with its facts
% ([read-facts]), then run the solver, adding the clauses of its stuck leaves
% proved by tac ([rounds]); the goal becomes [itp_goal E BE T N (Ck -> ..
% -> C1 -> F)] where the solver proves node N, the clauses C1 .. Ck
% proved by the theory.  With [Set Mitauto Trace], each clause is printed.
% One Elpi call for all: each call costs a translation of the context
% (0.5 s on sat4_10_1, a goal of 40 clauses).
solve (goal Ctx _ Ty _ [str "run", tac Tac] as G) GL :- !,
  read-facts Ctx Ty Hs F FPs S N K, goal-node S N Ps J,
  rounds Tac FPs S Ps J F [] S' N' F' CQs,
  std.map CQs snd Qs, std.append Qs Hs Args,
  marked S' N' F' Args _X P, back K P Q, refine.no_check Q G GL.

}}.

(* [Set Mitauto Trace] prints each clause proved by the theory. *)
Elpi Query lp:{{ coq.option.add ["Mitauto", "Trace"] (coq.option.bool ff) ff }}.

From Ltac2 Require Import Ltac2.

(* Proves [itp_goal E BE T N F] by [solve_sound], when [solve T N] is
   known to give [Valid [::]] ([elpi mitauto run] has just computed it): the
   proof [solve_sound .. (erefl <: solve T N = Valid [::])] is not checked
   here; at Qed the kernel checks, in the VM, that [solve T N] gives
   [Valid [::]] and that F is the meaning of node N. *)
Ltac2 itp_close () := Control.enter (fun () =>
  lazy_match! goal with
  | [ |- itp_goal ?e ?be ?t ?n _ ] =>
    let eq := Constr.Unsafe.make (Constr.Unsafe.Cast
      '(@erefl (result nat) (Valid [::])) Constr.Cast.vm '(solve $t $n = Valid [::])) in
    Std.vm_cast_no_check (Constr.Unsafe.make (Constr.Unsafe.App '@solve_sound [| e; be; t; n; eq |]))
  end).
(* Moves the Prop hypotheses (without body) into the goal, in their order:
   the Elpi call then sees a small context.  The cost of an Elpi call
   grows with the hypotheses of its context, at its entry and for each
   goal it creates (sat4_10_1, 40 hypotheses: mitauto 1.52 s with
   them in the context, 0.66 s with them in the goal).  When the
   hypotheses cannot be moved (another hypothesis depends on one), the
   context is left as it is: the reader takes its Prop hypotheses.  The
   theory gets them back as hypotheses of its context ([theory-in]): it
   may need them (lia on a leaf clause of tests/Suite.v). *)
Ltac2 itp_revert () := Control.enter (fun () =>
  let prop (_, b, t) := match b with
    | None => Constr.equal (Constr.type t) 'Prop
    | Some _ => false end in
  let ids := List.map (fun (id, _, _) => id) (List.filter prop (Control.hyps ())) in
  Control.plus (fun () => Std.revert ids) (fun _ => ())).
Set Default Proof Mode "Classic".

(* [mitauto tac]: move the Prop hypotheses into the goal ([itp_revert]),
   add the facts of the decidable atoms (Dec.v), read the
   goal, its boolean operators as connectives (BoolForm.v), and run the
   solver with the theory [tac] (on each leaf clause, premises
   introduced), then close the goal. *)
Tactic Notation "mitauto" tactic(tac) :=
  ltac2:(itp_revert ()); elpi mitauto run ltac_tactic:(intros; tac);
  ltac2:(itp_close ()).

(* [mitauto]: the solver alone. *)
Tactic Notation "mitauto" := mitauto fail.
