(* The mathcomp profile of the preprocessor (prep/README.md): the helper
   facts of the booleans of mathcomp, the table prep-helper of the
   database prep.hooks (prep/elpi/hooks.elpi).  Each lemma is added when
   its symbol is in the problem; its statement is its type.  No axiom. *)
From elpi Require Import elpi.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype.
From Prep Require Import Prep.

Lemma prep_true : is_true true.
Proof. by []. Qed.

Lemma prep_false : ~ is_true false.
Proof. by []. Qed.

Lemma prep_andb : forall a b : bool, is_true a /\ is_true b <-> is_true (a && b).
Proof. by move=> a b; apply: rwP andP. Qed.

Lemma prep_orb : forall a b : bool, is_true a \/ is_true b <-> is_true (a || b).
Proof. by move=> a b; apply: rwP orP. Qed.

Lemma prep_negb : forall a : bool, ~ is_true a <-> is_true (~~ a).
Proof. by move=> a; apply: rwP negP. Qed.

Lemma prep_implb : forall a b : bool, (is_true a -> is_true b) <-> is_true (a ==> b).
Proof. by move=> a b; apply: rwP implyP. Qed.

Lemma prep_eqP (T : eqType) : forall x y : T, x = y <-> is_true (x == y).
Proof. by move=> x y; apply: rwP eqP. Qed.

Lemma prep_bool_ext : forall a b : bool, a = b <-> (is_true a <-> is_true b).
Proof. by move=> [] [] /=; split=> // -[H1 H2]; [move: (H1 erefl) | move: (H2 erefl)]. Qed.

(* The table: the symbol, the lemma.  [==] at an eqType E gives [eqP] at E
   and the extensionality of the booleans (its value is a boolean). *)
Elpi Accumulate prep.hooks lp:{{
  prep-helper {{ true }}  {{ prep_true }}.
  prep-helper {{ false }} {{ prep_false }}.
  prep-helper {{ andb }}  {{ prep_andb }}.
  prep-helper {{ orb }}   {{ prep_orb }}.
  prep-helper {{ negb }}  {{ prep_negb }}.
  prep-helper {{ implb }} {{ prep_implb }}.
  prep-helper (app [{{ @eq_op }}, E]) {{ @prep_eqP lp:E }}.
  prep-helper {{ bool }}  {{ prep_bool_ext }}.
  prep-helper (app [{{ @eq_op }}, _]) {{ prep_bool_ext }}.
}}.
