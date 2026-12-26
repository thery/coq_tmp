(* The development set of the preprocessor (prep/elpi/types.elpi): 35 lemmas
   of mathcomp's seq.v and ssrnat.v (boot 2.6), frozen on 25 December
   2026 before any change to the type encoding.  Each lemma is stated as
   in the library, and the tactic is given the earlier library lemmas
   that its library proof rewrites with, at the type of the goal
   ([(@cats1 T)]: monomorphic facts, so that this set measures the type
   encoding, not the monomorphisation).  Chosen: lemmas whose library
   proof is a few rewrites with earlier lemmas (no induction, no case
   analysis, no unfolding of a definition other than a notation), over
   several types (seq T, T, nat, bool, pred T).  Left out: the lemmas
   whose proof needs a computation step that no library lemma states
   (size [:: x] = 1, last x [::] = x, size [::] = 0).

   The file is not in _RocqProject: some goals are not proved.  The
   tactic is [dev], nano by default; tests/dev/run.sh runs the file with
   nano, nanoi or nanoi_kripke and a step budget, and prints one line per
   lemma (OK or FAIL). *)
From elpi Require Import elpi.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From Meson Require Import MesonFTerm MesonNano MesonNanoI MesonNanoIKripke.

Tactic Notation "dev" "[" ne_constr_list_sep(ls, ";") "]" :=
  elpi nano ltac_term_list:(ls); nano_check.

(* The step budget of the searches (calls of close). *)
Elpi Accumulate nano lp:{{ :before "nano-budget" nano-budget 20000. }}.

(* ---------------------------------------------------------------- seq.v *)

(* 1 *)
Lemma cat_rcons (T : Type) (x : T) (s1 s2 : seq T) : rcons s1 x ++ s2 = s1 ++ x :: s2.
Proof. dev [(@cats1 T); (@catA T); (@cat1s T)]. Qed.

(* 2 *)
Lemma rcons_cat (T : Type) (x : T) (s1 s2 : seq T) : rcons (s1 ++ s2) x = s1 ++ rcons s2 x.
Proof. dev [(@cats1 T); (@catA T)]. Qed.

(* 3 *)
Lemma count_cat (T : Type) (a : pred T) (s1 s2 : seq T) :
  count a (s1 ++ s2) = count a s1 + count a s2.
Proof. dev [(@size_filter T); (@filter_cat T); (@size_cat T)]. Qed.

(* 4 *)
Lemma has_rcons (T : Type) (a : pred T) (s : seq T) (x : T) :
  has a (rcons s x) = a x || has a s.
Proof. dev [(@cats1 T); (@has_cat T); (@has_seq1 T); orbC]. Qed.

(* 5 *)
Lemma all_rcons (T : Type) (a : pred T) (s : seq T) (x : T) :
  all a (rcons s x) = a x && all a s.
Proof. dev [(@cats1 T); (@all_cat T); (@all_seq1 T); andbC]. Qed.

(* 6 *)
Lemma count_predT (T : Type) (s : seq T) : count predT s = size s.
Proof. dev [(@size_filter T); (@filter_predT T)]. Qed.

(* 7 *)
Lemma has_predT (T : Type) (s : seq T) : has predT s = (0 < size s).
Proof. dev [(@has_count T); (@count_predT T)]. Qed.

(* 8 *)
Lemma has_pred0 (T : Type) (s : seq T) : has pred0 s = false.
Proof. dev [(@has_count T); (@count_pred0 T); ltnn]. Qed.

(* 9 *)
Lemma all_pred0 (T : Type) (s : seq T) : all pred0 s = (size s == 0).
Proof. dev [(@all_count T); (@count_pred0 T); (@eq_sym nat)]. Qed.

(* 10 *)
Lemma all_predT (T : Type) (s : seq T) : all predT s.
Proof. dev [(@all_count T); (@count_predT T); (@eqxx nat)]. Qed.

(* 11 *)
Lemma count_filter (T : Type) (a1 a2 : pred T) (s : seq T) :
  count a1 (filter a2 s) = count (predI a1 a2) s.
Proof. dev [(@size_filter T); (@filter_predI T)]. Qed.

(* 12 *)
Lemma size_filter_gt0 (T : Type) (a : pred T) (s : seq T) :
  (size (filter a s) > 0) = has a s.
Proof. dev [(@size_filter T); (@has_count T)]. Qed.

(* 13 *)
Lemma count_rev (T : Type) (a : pred T) (s : seq T) : count a (rev s) = count a s.
Proof. dev [(@size_filter T); (@filter_rev T); (@size_rev T)]. Qed.

(* 14 *)
Lemma has_rev (T : Type) (a : pred T) (s : seq T) : has a (rev s) = has a s.
Proof. dev [(@has_count T); (@count_rev T)]. Qed.

(* 15 *)
Lemma all_rev (T : Type) (a : pred T) (s : seq T) : all a (rev s) = all a s.
Proof. dev [(@all_count T); (@count_rev T); (@size_rev T)]. Qed.

(* 16 *)
Lemma count_nseq (T : Type) (a : pred T) (n : nat) (x : T) : count a (nseq n x) = a x * n.
Proof. dev [(@size_filter T); (@filter_nseq T); (@size_nseq T)]. Qed.

(* 17 *)
Lemma has_seqb (T : Type) (a : pred T) (b : bool) (x : T) : has a (nseq b x) = b && a x.
Proof. dev [(@has_nseq T); lt0b]. Qed.

(* 18 *)
Lemma all_nseqb (T : Type) (a : pred T) (b : bool) (x : T) : all a (nseq b x) = b ==> a x.
Proof. dev [(@all_nseq T); eqb0; implybE]. Qed.

(* 19 *)
Lemma drop_size (T : Type) (s : seq T) : drop (size s) s = [::].
Proof. dev [(@drop_oversize T); leqnn]. Qed.

(* 20 *)
Lemma take_size (T : Type) (s : seq T) : take (size s) s = s.
Proof. dev [(@take_oversize T); leqnn]. Qed.

(* 21 *)
Lemma rot_size (T : Type) (s : seq T) : rot (size s) s = s.
Proof. dev [(@rot_oversize T); leqnn]. Qed.

(* 22 *)
Lemma has_filter (T : eqType) (a : pred T) (s : seq T) : has a s = (filter a s != [::]).
Proof. dev [(@size_eq0 T); (@size_filter T); (@has_count T); lt0n]. Qed.

(* 23 *)
Lemma mem_catC (T : eqType) (x : T) (s1 s2 : seq T) : (x \in s1 ++ s2) = (x \in s2 ++ s1).
Proof. dev [(@mem_cat T); orbC]. Qed.

(* 24 *)
Lemma mem_take (T : eqType) (n : nat) (s : seq T) (x : T) : x \in take n s -> x \in s.
Proof. dev [(fun k => @cat_take_drop k T); (@mem_cat T); orTb]. Qed.

(* 25 *)
Lemma mem_drop (T : eqType) (n : nat) (s : seq T) (x : T) : x \in drop n s -> x \in s.
Proof. dev [(fun k => @cat_take_drop k T); (@mem_cat T); orbT]. Qed.

(* 26 *)
Lemma mem_last (T : eqType) (x : T) (s : seq T) : last x s \in x :: s.
Proof. dev [(@lastI T); (@mem_rcons T); (@mem_head T)]. Qed.

(* 27 *)
Lemma mem_belast (T : eqType) (s : seq T) (y : T) : {subset belast y s <= y :: s}.
Proof. dev [(@lastI T); (@mem_rcons T); (@mem_behead T)]. Qed.

(* 28 *)
Lemma mem_seq1 (T : eqType) (x y : T) : (x \in [:: y]) = (x == y).
Proof. dev [(@in_cons T); (@in_nil T); orbF]. Qed.

(* 29 *)
Lemma mem_head (T : eqType) (x : T) (s : seq T) : x \in x :: s.
Proof. dev [(@in_cons T); (@eqxx T); orTb]. Qed.

(* ------------------------------------------------------------- ssrnat.v *)

(* 30 *)
Lemma ltnW (m n : nat) : m < n -> m <= n.
Proof. dev [leqnSn; leq_trans]. Qed.

(* 31 *)
Lemma leq_addr (m n : nat) : n <= n + m.
Proof. dev [addnC; leq_addl]. Qed.

(* 32 *)
Lemma ltn_addr (m n p : nat) : m < n -> m < n + p.
Proof. dev [leq_trans; leq_addr]. Qed.

(* 33 *)
Lemma leq_add2r (p m n : nat) : (m + p <= n + p) = (m <= n).
Proof. dev [addnC; leq_add2l]. Qed.

(* 34 *)
Lemma ltn_add2r (p m n : nat) : (m + p < n + p) = (m < n).
Proof. dev [addnC; ltn_add2l]. Qed.

(* 35 *)
Lemma eqn_add2r (p m n : nat) : (m + p == n + p) = (m == n).
Proof. dev [addnC; eqn_add2l]. Qed.
