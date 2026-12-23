(* Coverage of mathcomp boot by meson: the generator of the test files.

   Views (constants whose statement ends with [reflect _ _]) are not goals
   (meson proves propositions): [BR M path] counts them.

   [Elpi boot_cov "M" N] looks at every lemma (constant whose type is a
   proposition) of the module M and of its submodules, in the order of
   the module, and prints, for each one:
   - [BC M path ind fe n c1 .. cn]: path its full name; ind = 1 when its
     proof term uses the recursor ([_ind], [_rect], [_rec], [_sind]) of a
     recursive inductive type (a proof by induction), 0 otherwise; fe = 1
     when the goal has a premise with an existential under a universal, or
     a cited lemma has an existential and a binder (Skolemization would
     need choice: meson [..] does not handle it), 0 otherwise; c1 .. cn the
     lemmas and views its proof term cites directly
     ([coq.env.dependencies]), without itself, recursors, the constants of
     [Corelib.Init] and of [Corelib.ssr.ssreflect] (logic and tactic
     plumbing: [eq_ind], [f_equal], [False_ind], [ssr_congr_arrow], ...;
     equality is given to meson by its own equality axioms) and the
     interpretation lemmas of views of Corelib's ssrbool ([introT],
     [elimTF], [equivPif], [iffP], ...: meson reads a view [reflect P b]
     as [P <-> b] itself);
   - [CVk line]: the line of the k-th test file of M (N lemmas per file):
     three attempts on the statement, each in [Fail (cut True; [intros _;
     once (time "path tac" ..) | ]; fail)] as in bench/run2.sh (the goal
     is not rebuilt; an error that [try] does not catch cannot stop the
     file): [l1] is [meson] (propositional), [alone] is [meson []]
     (first order, no lemma), [lemmas] is [meson [@c1; ..; @cn]] (only
     when n > 0);
   - [WVk line]: the same goal with [meson_why] (bench/MesonWhy.v) and
     the cited lemmas, for the coarse reason of a failure.
   bench/boot/run.sh extracts the lines. *)

From elpi Require Import elpi.
From mathcomp Require Import all_boot.

Elpi Command boot_cov.
Elpi Accumulate lp:{{

pred is-lemma i:gref.
is-lemma (const C) :- coq.env.typeof (const C) T, coq.typecheck T {{ Prop }} ok.

% A fact that may be cited: a lemma or a view (its statement ends, after
% unfolding, with [reflect _ _]: [eqP], [andP], ...).
pred is-fact i:gref.
is-fact G :- is-lemma G, !.
is-fact (const C) :- coq.env.typeof (const C) T, view-type T.

pred view-type i:term.
view-type T :- coq.reduction.lazy.whd T T1, view-whd T1.
pred view-whd i:term.
view-whd (prod N A B) :- !, @pi-decl N A x\ view-type (B x).
view-whd (app [global (indt I) | _]) :- coq.locate "reflect" (indt I).

pred path-string i:gref, o:string.
path-string GR S :- coq.gref->path GR P, coq.gref->id GR Id,
  std.string.concat "." {std.append P [Id]} S.

% [recursor GR Rec] : GR is the recursor of an inductive type; Rec = 1
% when the type is recursive.
pred recursor i:gref, o:int.
recursor (const C) Rec :-
  coq.gref->id (const C) Id, rex.match "^.*_\\(ind\\|rect\\|rec\\|sind\\)$" Id,
  rex.replace "_\\(ind\\|rect\\|rec\\|sind\\)$" "" Id Pre,
  coq.gref->path (const C) P, std.string.concat "." {std.append P [Pre]} Full,
  coq.locate-all Full L, std.mem L (loc-gref (indt I)), !,
  (coq.env.recursive? I, !, Rec = 1 ; Rec = 0).

pred plumbing i:gref.
plumbing GR :- path-string GR S,
  (rex.match "^Corelib[.]Init[.]" S ; rex.match "^Corelib[.]ssr[.]ssreflect[.]" S ;
   rex.match "^Corelib[.]ssr[.]ssrbool[.]\\(intro\\|elim\\)\\(T\\|F\\|N\\|Nf\\|TF\\|TFn\\|NTF\\|P\\)$" S ;
   rex.match "^Corelib[.]ssr[.]ssrbool[.]\\(equivPif\\|equivPifn\\|xorPif\\|xorPifn\\|iffP\\|appP\\)$" S), !.

pred cited i:gref, i:gref.
cited Self D :- not (D = Self), is-fact D, not (recursor D _), not (plumbing D).

% [fe T] : T has an existential under a universal, Skolemization would
% need choice (meson [..] refuses): T is a cited lemma with a variable or
% premise and an existential, or a goal with such a premise.
pred has-ex i:term.
has-ex T :- coq.env.term-dependencies T S, coq.locate "ex" EX, coq.gref.set.mem EX S.
pred fe-lemma i:gref.
fe-lemma (const C) :- coq.env.typeof (const C) T, T = prod _ _ _, has-ex T.
pred fe-goal i:term.
fe-goal (prod _ A _) :- coq.typecheck A {{ Prop }} ok, A = prod _ _ _, has-ex A, !.
fe-goal (prod N A B) :- @pi-decl N A x\ fe-goal (B x).

pred ind-used i:list gref.
ind-used L :- std.exists L (d\ recursor d 1).

pred lemma-line i:string, i:int, i:int, i:gref.
lemma-line M N K GR :-
  path-string GR P,
  coq.env.dependencies GR _ S, coq.gref.set.elements S Deps,
  std.filter Deps (cited GR) Cs,
  (ind-used Deps, !, Ind = "1" ; Ind = "0"),
  coq.env.typeof GR TGR,
  ((fe-goal TGR ; std.exists Cs fe-lemma), !, FE = "1" ; FE = "0"),
  std.map Cs path-string CsS,
  std.length Cs NC,
  coq.say {calc ("BC " ^ M ^ " " ^ P ^ " " ^ Ind ^ " " ^ FE ^ " " ^ {std.any->string NC} ^ " " ^ {std.string.concat " " CsS})},
  F is K div N, Tag is "CV" ^ {std.any->string F}, WTag is "WV" ^ {std.any->string F},
  Goal is "Goal ltac:(let t := type of @" ^ P ^ " in exact t). Proof.",
  attempt Tag Goal P "l1" "meson",
  attempt Tag Goal P "alone" "meson []",
  (NC > 0, !,
   std.map CsS (c\ r\ r is "@" ^ c) CsA,
   attempt Tag Goal P "lemmas" {calc ("meson [" ^ {std.string.concat "; " CsA} ^ "]")},
   std.map CsS (c\ r\ r is " (@" ^ c ^ ")") CsW
  ; CsW = []),
  coq.say {calc (WTag ^ " " ^ Goal ^ " intros. Fail (first [timeout 5 (elpi meson_why \"" ^ P ^ "\"" ^ {std.string.concat "" CsW} ^ ") | idtac \"WHY " ^ P ^ " why-timeout\"]; fail). Abort.")}.

pred attempt i:string, i:string, i:string, i:string, i:string.
attempt Tag Goal P Name Tac :-
  coq.say {calc (Tag ^ " " ^ Goal ^ " Fail (cut True; [intros _; once (time \"" ^ P ^ " " ^ Name ^ "\" (timeout 5 (solve [" ^ Tac ^ "]))) | ]; fail). Abort.")}.

pred grefs i:module-item, o:list gref.
grefs (gref G) [G] :- !.
grefs (submodule _ Is) Rs :- !, std.flatten {std.map Is grefs} Rs.
grefs _ [].

main [str Path, int N] :-
  coq.locate-module Path MP, rex.split "[.]" Path Parts, std.last Parts M,
  std.flatten {std.map {coq.env.module MP} grefs} Rs,
  std.filter Rs is-lemma Ls,
  std.forall Rs (g\ sigma P\ (not (is-lemma g), is-fact g, !, path-string g P, coq.say {calc ("BR " ^ M ^ " " ^ P)} ; true)),
  std.fold Ls 0 (g\ k\ k1\ lemma-line M N k g, k1 is k + 1) _.
}}.
