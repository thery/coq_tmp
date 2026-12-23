(* The [meson] tactic: proof search in Elpi (database [meson.db],
   MesonReify.v, shared with [meson [..]] (MesonFO.v) and [imeson]),
   checking in Rocq by [MesonCore.meson_dec] or [MesonClassic.meson_sound].
   Nothing in this file is trusted. *)

From elpi Require Import elpi.
From mathcomp Require Import ssreflect ssrbool seq.
From Stdlib Require Import Classical_Prop.
From Meson Require Export MesonReify MesonClassic.

Elpi Tactic meson.
Elpi Accumulate Db meson.db.
Elpi Accumulate lp:{{

% A clause is known by its number K (a nat) in [cnf false false f].
type clause term -> inst.

% The clauses are ground: comparing budgets is enough to cache solutions.
cache-by-budget.

% Clauses not used in the search (Harrison's simpcnf): tautologies, then
% clauses subsumed by another one, and repeated clauses (the first is kept).
pred tautology i:pair int (list lit).
tautology (pr _ C) :- std.mem C L, compl L M, std.mem! C M.

pred useless i:list (pair int (list lit)), i:pair int (list lit).
useless Cs (pr K C) :- std.mem Cs (pr J D), not (J = K), subset D C,
  (J < K ; not (subset C D)).

% [simp-rules Cls Rules]: the rules of the clauses Cls, numbered from 0,
% that are kept.
pred simp-rules i:list (list lit), o:list prop.
simp-rules Cls Rules :-
  number 0 Cls Cs0, std.filter Cs0 (c\ not (tautology c)) Cs,
  std.filter Cs (c\ not (useless Cs c)) Kept,
  std.flatten {std.map Kept rules} Rules.

pred subset i:list lit, i:list lit.
subset D C :- std.forall D (std.mem! C).

pred rules i:pair int (list lit), o:list prop.
rules (pr K C) Rs :- nat K KT, clause-rules (clause KT) C Rs.

% The certificate of MesonCore.v for a tableau.
pred cert i:tab, o:term.
cert red {{ Red }}.
cert (ext (clause K) Ts) {{ Ext lp:K lp:Cs }} :- certs Ts Cs.

pred certs i:list tab, o:term.
certs [] {{ Done }}.
certs [T|Ts] {{ Next lp:C lp:Cs }} :- cert T C, certs Ts Cs.

% [sound-theorem Atoms Thm]: [meson_dec] with the witnesses (no axiom)
% when every atom in Prop is decidable ([MesonDec] instances; booleans
% always are), [meson_sound] otherwise, applied to the environments.
pred sound-theorem i:pair (list term) (list term), o:term.
sound-theorem (pr Ps Bs) Thm :-
  rocq-seq {{ bool }} Bs Benv, rocq-seq {{ Prop }} Ps Env,
  if (std.map Ps dec-witness Ws) (all-dec Ws W, Thm = {{ meson_dec lp:Env lp:Benv lp:W }})
     (Thm = {{ meson_sound lp:Env lp:Benv }}).

% The goal P, with the hypotheses in Prop as premises, is proved by the
% soundness theorem applied to its formula F and the certificate.
solve (goal _ _ _ _ Args as Goal) GL :- with-tags Args [] (solve-goal Goal GL).

pred solve-goal i:goal, o:list sealed-goal.
solve-goal (goal Ctx _ G _ _ as Goal) GL :-
  prop-hyps {std.rev Ctx} Hs, std.unzip Hs Xs Ts,
  std.fold-right Ts G (t\ g\ p\ p = prod `_` t (_\ g)) P,
  with-shared [G|Ts] (clausal-form P {{ false }} F Atoms Cls, simp-rules Cls Rules,
    search Rules (_\ true) (ext (clause K) Tabs)),
  sound-theorem Atoms Thm, certs Tabs Cert,
  coq.mk-app {{ lp:Thm lp:F lp:K lp:Cert _ }} Xs Proof,
  refine Proof Goal GL.

}}.

(* [meson tags]: the tags (README, "Tags") are passed to the Elpi tactic as
   strings and, after [budget] or [size], integers (a notation per number
   of integers: [ident_list] cannot hold one). *)
Ltac meson_close m := intros; m; vm_compute; reflexivity.
Tactic Notation "meson" ident_list(t) := meson_close ltac:(elpi meson ltac_string_list:(t)).
Tactic Notation "meson" ident_list(t) integer(n) ident_list(t2) :=
  meson_close ltac:(elpi meson ltac_string_list:(t) ltac_int:(n) ltac_string_list:(t2)).
Tactic Notation "meson" ident_list(t) integer(n) ident_list(t2) integer(n2) ident_list(t3) :=
  meson_close ltac:(elpi meson ltac_string_list:(t) ltac_int:(n) ltac_string_list:(t2)
    ltac_int:(n2) ltac_string_list:(t3)).

(* [meson_split n]: HOL Light's SPLIT_TAC before MESON, by case analysis.
   The goal is refuted ([NNPP]), the hypotheses are put in negation normal
   form at the top, then the first disjunction is split, at most n times on
   a branch (HOL Light's meson_split_limit is 8; ours is 2), and [meson]
   proves each case. *)
Ltac meson_nnf :=
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | H : _ <-> _ |- _ => destruct H
  | H : ~ (_ \/ _) |- _ => apply not_or_and in H
  | H : ~ (_ -> _) |- _ => apply imply_to_and in H
  | H : ~ ~ _ |- _ => apply NNPP in H
  | H : ~ (_ <-> _) |- _ => unfold iff in H
  | H : ~ (_ /\ _) |- _ => apply not_and_or in H
  | H : ?A -> ?B |- _ =>
      lazymatch type of A with Prop =>
      lazymatch type of B with Prop =>
      lazymatch B with False => fail | _ => apply imply_to_or in H end end end
  end.

Ltac meson_cases n :=
  meson_nnf;
  lazymatch n with
  | S ?m => lazymatch goal with
            | H : _ \/ _ |- _ => destruct H as [H|H]; meson_cases m
            | _ => meson
            end
  | _ => meson
  end.

Tactic Notation "meson_split" constr(n) :=
  intros; apply NNPP; intro; meson_cases n.
Tactic Notation "meson_split" := meson_split 2.
