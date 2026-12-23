(* The shape of the conclusion of the lemmas of a module of mathcomp boot
   (bench/boot/BOOT-COVERAGE.md): [Elpi boot_shape "M"] prints
   [SH path shape] for each lemma (constant whose type is a proposition)
   of M and of its submodules (the calls are at the end of this file:
   rocq c -R . Meson bench/boot/Shape.v | grep '^SH' > bench/boot/shapes.txt),
   where shape is the first of:
   - beq: the conclusion, after the universals and premises, is an
     equation between booleans ([andbC : a && b = b && a]);
   - eq: another equation;
   - heq: a constant that unfolds (head reduction) to a universal whose
     conclusion is an equation ([f =1 g], [cancel f g], [injective f]);
   - iff: an equivalence;
   - prop: anything else (a boolean [is_true b], a connective, ...). *)

From elpi Require Import elpi.
From mathcomp Require Import all_boot.

Elpi Command boot_shape.
Elpi Accumulate lp:{{

pred is-lemma i:gref.
is-lemma (const C) :- coq.env.typeof (const C) T, coq.typecheck T {{ Prop }} ok.

pred shape i:term, i:int, o:string.
shape (prod N A B) D S :- !, @pi-decl N A x\ shape (B x) D S.
shape {{ @eq bool _ _ }} D S :- !, (D = 0, !, S = "beq" ; S = "heq").
shape {{ @eq _ _ _ }} D S :- !, (D = 0, !, S = "eq" ; S = "heq").
shape {{ _ <-> _ }} 0 "iff" :- !.
shape (app [global (const C) | Args]) 0 S :-
  coq.env.const C (some Bo) _, coq.mk-app Bo Args T, coq.reduction.lazy.whd T T1,
  T1 = prod _ _ _, shape T1 1 S, S = "heq", !.
shape (global (const C)) 0 S :- !, shape (app [global (const C)]) 0 S.
shape _ _ "prop".

pred grefs i:module-item, o:list gref.
grefs (gref G) [G] :- !.
grefs (submodule _ Is) Rs :- !, std.flatten {std.map Is grefs} Rs.
grefs _ [].

main [str Path] :-
  coq.locate-module Path MP,
  std.flatten {std.map {coq.env.module MP} grefs} Rs,
  std.forall Rs (g\ sigma T S P Id\ (is-lemma g, !, coq.env.typeof g T,
    (shape T 0 S, ! ; S = "prop"),
    coq.gref->path g P, coq.gref->id g Id,
    coq.say {calc ("SH " ^ {std.string.concat "." {std.append P [Id]} } ^ " " ^ S)}) ; true).
}}.
Elpi boot_shape "Corelib.ssr.ssrbool".
Elpi boot_shape "Corelib.ssr.ssrfun".
Elpi boot_shape "mathcomp.boot.ssrbool".
Elpi boot_shape "mathcomp.boot.ssrfun".
Elpi boot_shape "mathcomp.boot.eqtype".
Elpi boot_shape "mathcomp.boot.ssrnat".
Elpi boot_shape "mathcomp.boot.seq".
Elpi boot_shape "mathcomp.boot.choice".
Elpi boot_shape "mathcomp.boot.path".
Elpi boot_shape "mathcomp.boot.div".
Elpi boot_shape "mathcomp.boot.fintype".
Elpi boot_shape "mathcomp.boot.fingraph".
Elpi boot_shape "mathcomp.boot.tuple".
Elpi boot_shape "mathcomp.boot.finfun".
Elpi boot_shape "mathcomp.boot.bigop".
Elpi boot_shape "mathcomp.boot.monoid".
Elpi boot_shape "mathcomp.boot.nmodule".
Elpi boot_shape "mathcomp.boot.finset".
Elpi boot_shape "mathcomp.boot.prime".
Elpi boot_shape "mathcomp.boot.binomial".
Elpi boot_shape "mathcomp.boot.generic_quotient".
Elpi boot_shape "mathcomp.boot.ssrAC".
