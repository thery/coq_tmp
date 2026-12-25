(* The development set of the preprocessor (prep/): 42 lemmas of
   mathcomp's seq.v (boot/seq.v) and ssrnat.v (boot/ssrnat.v), each
   stated as in the library and given to nano with the earlier library
   lemmas its library proof uses (the [rewrite] chain of the library
   proof, in the same order), as polymorphic facts ([@cats1], not
   [cats1 s x]).  Steps that the library proof does by computation are
   not given as facts unless the library has a lemma for them (named in
   the comment): those goals test the preprocessor's own handling of
   definitions.  The set was frozen (25 December 2026) before any change
   to the preprocessor; only the proof lines change: [nano [..]. Qed.]
   for a goal proved, [Fail nano [..]. Abort.] otherwise.  The first
   line of each comment is the library proof. *)
From elpi Require Import elpi.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From Meson Require Import MesonFCheck MesonNano.

(* The step budget of nano for this file: a goal not proved within it is a
   failure (MesonNano.v, nano-budget). *)
Elpi Accumulate nano lp:{{ :before "nano-budget" nano-budget 20000 :- !. }}.

(* ------------------------------------------------------------- seq.v *)

(* size_rcons: by rewrite -cats1 size_cat addnC. *)
Lemma dev_size_rcons (T : Type) (s : seq T) (x : T) :
  size (rcons s x) = (size s).+1.
Proof. Fail nano [@cats1; @size_cat; @addnC]. Abort.

(* last_rcons: by rewrite -cats1 last_cat. *)
Lemma dev_last_rcons (T : Type) (x : T) (s : seq T) (z : T) :
  last x (rcons s z) = z.
Proof. Fail nano [@cats1; @last_cat]. Abort.

(* cat_rcons: by rewrite -cats1 -catA (cat1s: the computation step). *)
Lemma dev_cat_rcons (T : Type) (x : T) (s1 s2 : seq T) :
  rcons s1 x ++ s2 = s1 ++ x :: s2.
Proof. Fail nano [@cats1; @catA; @cat1s]. Abort.

(* rcons_cat: by rewrite -!cats1 catA. *)
Lemma dev_rcons_cat (T : Type) (x : T) (s1 s2 : seq T) :
  rcons (s1 ++ s2) x = s1 ++ rcons s2 x.
Proof. Fail nano [@cats1; @catA]. Abort.

(* count_cat: by rewrite -!size_filter filter_cat size_cat. *)
Lemma dev_count_cat (T : Type) (a : pred T) (s1 s2 : seq T) :
  count a (s1 ++ s2) = count a s1 + count a s2.
Proof. Fail nano [@size_filter; @filter_cat; @size_cat]. Abort.

(* has_rcons: by rewrite -cats1 has_cat has_seq1 orbC. *)
Lemma dev_has_rcons (T : Type) (a : pred T) (s : seq T) (x : T) :
  has a (rcons s x) = a x || has a s.
Proof. Fail nano [@cats1; @has_cat; @has_seq1; @orbC]. Abort.

(* all_rcons: by rewrite -cats1 all_cat all_seq1 andbC. *)
Lemma dev_all_rcons (T : Type) (a : pred T) (s : seq T) (x : T) :
  all a (rcons s x) = a x && all a s.
Proof. Fail nano [@cats1; @all_cat; @all_seq1; @andbC]. Abort.

(* count_predT: by rewrite -size_filter filter_predT. *)
Lemma dev_count_predT (T : Type) (s : seq T) : count predT s = size s.
Proof. Fail nano [@size_filter; @filter_predT]. Abort.

(* has_pred0: by rewrite has_count count_pred0 (ltnn: the computation
   step 0 < 0 = false). *)
Lemma dev_has_pred0 (T : Type) (s : seq T) : has pred0 s = false.
Proof. Fail nano [@has_count; @count_pred0; @ltnn]. Abort.

(* all_predT: by rewrite all_count count_predT (eqxx: the step n == n). *)
Lemma dev_all_predT (T : Type) (s : seq T) : all predT s.
Proof. Fail nano [@all_count; @count_predT; @eqxx]. Abort.

(* rot0: by rewrite /rot drop0 take0 cats0. *)
Lemma dev_rot0 (T : Type) (s : seq T) : rot 0 s = s.
Proof. Fail nano [@drop0; @take0; @cats0]. Abort.

(* size_rot: by rewrite -[s in RHS]cat_take_drop /rot !size_cat addnC. *)
Lemma dev_size_rot (T : Type) (n0 : nat) (s : seq T) : size (rot n0 s) = size s.
Proof. Fail nano [@cat_take_drop; @size_cat; @addnC]. Abort.

(* rot_size_cat: by rewrite /rot take_size_cat ?drop_size_cat. *)
Lemma dev_rot_size_cat (T : Type) (s1 s2 : seq T) :
  rot (size s1) (s1 ++ s2) = s2 ++ s1.
Proof. Fail nano [@take_size_cat; @drop_size_cat]. Abort.

(* has_rot: by rewrite has_cat orbC -has_cat cat_take_drop. *)
Lemma dev_has_rot (T : Type) (n0 : nat) (s : seq T) (a : pred T) :
  has a (rot n0 s) = has a s.
Proof. Fail nano [@has_cat; @orbC; @cat_take_drop]. Abort.

(* rev_rcons: by rewrite -cats1 rev_cat. *)
Lemma dev_rev_rcons (T : Type) (s : seq T) (x : T) : rev (rcons s x) = x :: rev s.
Proof. Fail nano [@cats1; @rev_cat]. Abort.

(* count_rev: by rewrite -!size_filter filter_rev size_rev. *)
Lemma dev_count_rev (T : Type) (a : pred T) (s : seq T) : count a (rev s) = count a s.
Proof. Fail nano [@size_filter; @filter_rev; @size_rev]. Abort.

(* has_rev: by rewrite !has_count count_rev. *)
Lemma dev_has_rev (T : Type) (a : pred T) (s : seq T) : has a (rev s) = has a s.
Proof. Fail nano [@has_count; @count_rev]. Abort.

(* all_rev: by rewrite !all_count count_rev size_rev. *)
Lemma dev_all_rev (T : Type) (a : pred T) (s : seq T) : all a (rev s) = all a s.
Proof. Fail nano [@all_count; @count_rev; @size_rev]. Abort.

(* mem_seq1: by rewrite in_cons orbF (in_nil: the step x \in [::]). *)
Lemma dev_mem_seq1 (T : eqType) (x y : T) : (x \in [:: y]) = (x == y).
Proof. Fail nano [@in_cons; @orbF; @in_nil]. Abort.

(* mem_catC: by rewrite !mem_cat orbC. *)
Lemma dev_mem_catC (T : eqType) (x : T) (s1 s2 : seq T) :
  (x \in s1 ++ s2) = (x \in s2 ++ s1).
Proof. Fail nano [@mem_cat; @orbC]. Abort.

(* mem_rcons: by move=> x; rewrite -cats1 /= mem_cat mem_seq1 orbC in_cons. *)
Lemma dev_mem_rcons (T : eqType) (s : seq T) (y : T) : rcons s y =i y :: s.
Proof. Fail nano [@cats1; @mem_cat; @mem_seq1; @orbC; @in_cons]. Abort.

(* mem_last: by rewrite lastI mem_rcons mem_head. *)
Lemma dev_mem_last (T : eqType) (x : T) (s : seq T) : last x s \in x :: s.
Proof. Fail nano [@lastI; @mem_rcons; @mem_head]. Abort.

(* size_filter_gt0: by rewrite size_filter -has_count. *)
Lemma dev_size_filter_gt0 (T : Type) (a : pred T) (s : seq T) :
  (size (filter a s) > 0) = has a s.
Proof. Fail nano [@size_filter; @has_count]. Abort.

(* map_rcons: by rewrite -!cats1 map_cat. *)
Lemma dev_map_rcons (T1 T2 : Type) (f : T1 -> T2) (s : seq T1) (x : T1) :
  map f (rcons s x) = rcons (map f s) (f x).
Proof. Fail nano [@cats1; @map_cat]. Abort.

(* ---------------------------------------------------------- ssrnat.v *)

(* addnCAC: by rewrite addnC addnA addnAC. *)
Lemma dev_addnCAC (m n p : nat) : m + n + p = p + n + m.
Proof. Fail nano [@addnC; @addnA; @addnAC]. Abort.

(* addnACl: by rewrite (addnC m) addnC addnCA. *)
Lemma dev_addnACl (m n p : nat) : m + n + p = n + (p + m).
Proof. Fail nano [@addnC; @addnCA]. Abort.

(* eqn_add2r: by rewrite -!(addnC p) eqn_add2l. *)
Lemma dev_eqn_add2r (p m n : nat) : (m + p == n + p) = (m == n).
Proof. Fail nano [@addnC; @eqn_add2l]. Abort.

(* subnDr: by rewrite -!(addnC p) subnDl. *)
Lemma dev_subnDr (p m n : nat) : (m + p) - (n + p) = m - n.
Proof. Fail nano [@addnC; @subnDl]. Abort.

(* subnS: by rewrite -addn1 subnDA subn1. *)
Lemma dev_subnS (m n : nat) : m - n.+1 = (m - n).-1.
Proof. Fail nano [@addn1; @subnDA; @subn1]. Abort.

(* leq_subLR: by rewrite -subn_eq0 -subnDA. *)
Lemma dev_leq_subLR (m n p : nat) : (m - n <= p) = (m <= n + p).
Proof. Fail nano [@subn_eq0; @subnDA]. Abort.

(* leq_subr: by rewrite leq_subLR leq_addl. *)
Lemma dev_leq_subr (m n : nat) : n - m <= n.
Proof. Fail nano [@leq_subLR; @leq_addl]. Abort.

(* ltnn: by rewrite ltnNge leqnn. *)
Lemma dev_ltnn (n : nat) : (n < n) = false.
Proof. Fail nano [@ltnNge; @leqnn]. Abort.

(* subnDAC: by rewrite addnC subnDA. *)
Lemma dev_subnDAC (m n p : nat) : m - (n + p) = m - p - n.
Proof. Fail nano [@addnC; @subnDA]. Abort.

(* mulnSr: by rewrite addnC mulnS. *)
Lemma dev_mulnSr (m n : nat) : m * n.+1 = m * n + m.
Proof. Fail nano [@addnC; @mulnS]. Abort.

(* leq_mul2r: by rewrite -!(mulnC m) leq_mul2l. *)
Lemma dev_leq_mul2r (m n1 n2 : nat) : (n1 * m <= n2 * m) = (m == 0) || (n1 <= n2).
Proof. Fail nano [@mulnC; @leq_mul2l]. Abort.

(* eqn_mul2l: by rewrite eqn_leq !leq_mul2l -orb_andr -eqn_leq. *)
Lemma dev_eqn_mul2l (m n1 n2 : nat) : (m * n1 == m * n2) = (m == 0) || (n1 == n2).
Proof. Fail nano [@eqn_leq; @leq_mul2l; @orb_andr]. Abort.

(* ltn_mul2l: by rewrite lt0n !ltnNge leq_mul2l negb_or. *)
Lemma dev_ltn_mul2l (m n1 n2 : nat) : (m * n1 < m * n2) = (0 < m) && (n1 < n2).
Proof. Fail nano [@lt0n; @ltnNge; @leq_mul2l; @negb_or]. Abort.

(* expnAC: by rewrite -!expnM mulnC. *)
Lemma dev_expnAC (m n1 n2 : nat) : (m ^ n1) ^ n2 = (m ^ n2) ^ n1.
Proof. Fail nano [@expnM; @mulnC]. Abort.

(* neq_ltn: by rewrite eqn_leq negb_and orbC -!ltnNge. *)
Lemma dev_neq_ltn (m n : nat) : (m != n) = (m < n) || (n < m).
Proof. Fail nano [@eqn_leq; @negb_and; @orbC; @ltnNge]. Abort.

(* addn_gt0: by rewrite !lt0n -negb_and addn_eq0. *)
Lemma dev_addn_gt0 (m n : nat) : (0 < m + n) = (0 < m) || (0 < n).
Proof. Fail nano [@lt0n; @negb_and; @addn_eq0]. Abort.

(* ltn_subRL: by rewrite !ltnNge leq_subLR. *)
Lemma dev_ltn_subRL (m n p : nat) : (n < p - m) = (m + n < p).
Proof. Fail nano [@ltnNge; @leq_subLR]. Abort.

(* leq_subCl: by rewrite !leq_subLR // addnC. *)
Lemma dev_leq_subCl (m n p : nat) : (m - n <= p) = (m - p <= n).
Proof. Fail nano [@leq_subLR; @addnC]. Abort.
