# Cleaning of the IEL transcription: induction principles

Note: the files were later moved to `meson/iel/` without the `iel_` prefix
(`iel_sc.v` became `iel/sc.v`), then to the top-level directory
`epistemic-logic/` (logical name `EpistemicLogic`, `iel_sc.v` is now
`epistemic-logic/sc.v`).  This log keeps the old names.

Branch meson-iel-clean.  Counts are `coqwc` spec/proof lines.
"before" is c62011a, "theirs" is Hagemeier & Kirst.

| file            | before  | after   | theirs                       |
|-----------------|---------|---------|------------------------------|
| iel_sc.v        | 128/348 | 216/354 | 192/399 (decidability.v, with decide) |
| iel_decide.v    |  86/137 |  73/107 |                              |
| sc + decide     | 214/485 | 289/461 | 192/399                      |
| iel_perm.v      |  89/162 |  89/168 | 301/1358                     |
| iel_gk3c.v      | 141/376 | 141/374 | 116/362                      |

## 1. Rules as data, one eliminator for the rule table

The calculus is a function `prems` from a sequent to the premise lists of
the rules that conclude it.  `derivable` and `derivh` (with heights) are
defined once.  The IEL rules are *shapes*: a premise is a context
operation together with a succedent.  There is one eliminator, `gen_ind`
(induction over the rule table), and one transport lemma, `derivh_lift`
(a derivation moves along any `liftable` relation).

What this gave, lemma by lemma (lines from `Lemma` to `Qed`):

| lemma                            | before | after |
|----------------------------------|--------|-------|
| weakening (`gen_mono`, `genhW`)  | 36     | 8 (`liftable_sub`) + 1-line instances |
| height-preserving inversion (`genh_inv`) | 44 | 17 |
| `genh_iff_gen`                   | 41     | 14 (`derivableP`, generic) |
| `cut_right`                      | 52     | 19    |
| `gen_cut`                        | 33     | 42    |
| `gen2nd`                         | 22     | 27    |
| decision (`iel_decide`)          | 137    | 107 (`LfixP`: one fixed point for any finite calculus) |

The cost is the spec side.  The 13 constructors of the old inductive
become 13 one-line lemmas (`genV` ... `genKB`, and again for `genh`),
plus the generic definitions.  Each constructor lemma is a single
`apply: gen_rule`.  The inductions by case on the shape (`gen2nd`,
`gen_cut`, `genh_ielgmd` in `iel_perm`) are a little longer than a
direct `elim`: they first split "right rule / left rule of a formula
of the context" and then case on the formula.

Excerpt: weakening, before (one case per constructor):

    move=> G O s GO H; elim: H O GO => {G s} [G k Hk|G u Hu|G s t _ IH|
      ...
    - exact/genV/GO.
    - exact: genIL (GO _ Hi) (IH1 _ GO) (IH2 _ (sub_cons2 GO)).
      ... (11 cases)

after (a rule of a context is a rule of a larger context):

    Lemma liftable_sub : liftable (prems D) Rsub.
    Proof.
    move=> [G u] [O _] _ [/= <- GO] /mapP[sh /(shapes_sub GO) Hsh ->]; right.
    exists (inst O u sh); first exact: map_f.
    move=> _ /mapP[p Hp ->]; exists (capp unK p.1 G, odflt u p.2) => //.
      exact: map_f.
    by split=> //; apply: capp_sub GO; apply: unK_incl.
    Qed.

Excerpt: inversion.  Before, `genh_inv` had 3 hypotheses (one for each
connective) and 12 cases.  After, there is one hypothesis: "each left
rule of B has a premise that only adds formulas of L".
`inversionAnd` then reads:

    move=> H; apply: (genh_inv (B := s ∧ t) (L := [:: s; t])) H _ _ => //.
    - by move=> v sh; rewrite inE => /eqP->; exists [:: s; t]; rewrite ?mem_head.
    all: by move=> w; rewrite !inE => /orP[]->; rewrite ?orbT.

## 2. Cut-elimination principle

The lexicographic induction splits into two parts.

- Outer part, on the cut formula: `subf_ind` (induction through the
  immediate subformulas) replaces the `fsize` bound.  It is shared by
  `gen_cut` (iel_sc) and `cutElimination` (iel_gk3c).
  - In gk3c the proof is now one line:
    `by elim/subf_ind: s A B => s IH; apply: cut_step.`
  - In gen_cut it removes the size arithmetic.
  - Gain: 2 lines in gk3c, 1 line in sc.
- Inner part, on the derivations: `gen_ind` on the left derivation, then
  `cut_right` (itself one `gen_ind`) on the right one, with the
  principal cases as hypotheses.  This part is generic only for calculi
  given as rule tables.  iel_gk3c still has its own inductive, so the
  inner part cannot be shared with it until gk3c is rewritten with
  (two-sided) shapes.  iel_perm has no cut induction of its own: its
  cut is a corollary of `gen_cut`.

## Verdict after iel_sc alone (superseded below)

- The rule-table eliminator shortens the generic lemmas a lot
  (weakening, inversion, heights, decision).
- It lengthens the statements, because each constructor becomes a
  lemma.
- On sc + decide, proof lines go down by 24 and spec lines go up by 75.
- The total is not shorter.  The gain would come from reuse: the same
  `derivable`/`liftable`/`LfixP` for gk3c and lk.
- All main theorems are closed under the global context
  (gen_cut, ndgen_iff, disjunction_ND, ndP, cutElim, cutElimination).

## 3. A separate generic file, and K as a rule table

The calculus-independent part now lives in `iel_rules.v`. It does not
import any logic file, not even iel_forms.v. It contains:

- `allp`;
- derivations and heights;
- `rprems` (the rules of a table of shapes), `rule`, `ruleh`, `ruleh0`,
  `rule_ind`, `ruleE`;
- `liftable`, `derivh_lift`, `rule_lift`;
- `Lfix`, `LfixP`, `Lfix_code` (decision by a least fixed point);
- context inclusions, and `rep`/`ctx` (finite sets of a list).

Formula-level material moved to iel_forms.v: `subf`, `subf_ind`, `scl`,
`remNotK` and the `Properties` predicates.  This is the only change to
iel_forms.v.

iel_gk3c.v (classical K) is now a rule table.  A premise adds formulas
to both sides of the conclusion, or, for the right rule of K, keeps the
unboxed antecedent and a single succedent.  On top of iel_rules:

- weakening is one `rule_lift`;
- the 6 height-preserving inversions are instances of one lemma
  (`liftable_inv`), which replaces `gk3ch_invL` and `gk3ch_invR`;
- the height-indexed inductive `gk3ch` and its 10 constructors are gone;
- cut uses `gk3c_ind` and the shape splitting `kshapes_split`;
- the decision is `Lfix_code` with a closure lemma; the hand-written
  step function and its two inductions are gone.

coqwc spec/proof (before = c62011a, mid = 20cf05b, after = cbc212c):

| file          | before  | mid     | after   | theirs |
|---------------|---------|---------|---------|--------|
| iel_rules.v (generic, paid once) | - | - | 88/100 | |
| iel_forms.v   | 77/5    | 77/5    | 118/48  | |
| iel_sc.v      | 128/348 | 216/354 | 165/288 | 192/399 (sc+decide) |
| iel_decide.v  | 86/137  | 73/107  | 29/45   | |
| iel_gk3c.v    | 141/376 | 141/374 | 131/257 | 116/362 |
| iel_perm.v    | 89/162  | 89/168  | 89/168  | 301/1358 |
| iel_ndc.v     | 161/337 | 161/337 | 161/341 | |

Totals (spec+proof):

| total                                  | before | after |
|----------------------------------------|--------|-------|
| sc + decide + gk3c + perm, iel_forms growth included, without iel_rules.v | 1549 | 1338 |
| the same, generic iel_rules.v included | 1549 | 1526 |
| proof lines only, same set (with iel_rules.v) | 1028 | 906 |

The generic file (188 lines) is paid once.
It is shared by iel_sc and iel_gk3c, and later by iel_lk.

Per lemma in iel_gk3c (lines from `Lemma` to `Qed`):

| lemma | before | after |
|---|---|---|
| `gk3ch_invL` + `gk3ch_invR` | 93 | 31 (`liftable_inv`) + 19 (`kshapes_split`) + 9 |
| `gk3_height` | 36 | 1 |
| `gk3chW` | 22 | 1 (+ 9 `kshapes_sub`, 8 `kinst_sub`) |
| `cut_step` | 59 | 48 |
| `cut_K` | 25 | 15 |
| decision (`stepc_mono`, `lambdac_gk3c`, `gk3c_lambdac`) | 86 | 19 (`kclosed`) + 9 (`lfixKP`) + 12 (`*_subf`) |

Excerpt: an inversion before (with the 48-line `gk3ch_invL`):

    apply: (gk3ch_invL (c := s ⊃ t) (LA := [::]) (LB := [:: s])) H
      (fun _ => id) _ _ => //.
    - move=> _ _ m A' B' [<- _] _ LB H _; apply/gk3chS/(gk3chW H (fun _ => id)).
      by move=> v; rewrite inE => /predU1P[->|//]; apply/LB/mem_head.
    by move=> v; rewrite inE => /eqP->.

after (one generic lemma for every side and connective):

    move=> sB H; apply: (gk3ch_inv (CA := [:: s ⊃ t]) (CB := [::]) (LA := [::])
      (LB := [:: s])) H _ _ _ _ => //; last by move=> v /[!inE] /eqP->.
    move=> sh /[!inE] /eqP->.
    by exists ([::], [:: s], true); [apply: mem_head|split].

Excerpt: decidability.  Before, a hand-written step function:

    Definition stepc X (g : goalc) :=
      let: (A, B) := g in
      [exists u in A, (u \in B) ||
          match val u with
          | Bot => true
          | Imp s t => ((A, rep (s :: ctx B)) \in X) && ...

plus 86 lines for its monotonicity and its two directions.  After:

    apply: (Lfix_code _ Rsub2_trans liftable_sub2 kcodeP kinU_f kclosed).

## 4. The K multiset calculus as a rule table (iel_lk.v)

Before, `lkh` was an inductive with 10 constructors, each closed under
permutations (`perm_eq` arguments), and the translation to `gk3ch` was
two inductions with one case per constructor (about 90 lines).

After, `lkh` is `derivh` of a rule table on iel_rules.v that reuses the
shapes of gk3c.  A rule is a gk3c rule with a *focused* principal formula
(`focus`, `fshapes`), and its premises are taken in the sequent without
that formula (`unfocus`):

    Definition lshapes g : seq (seq lprem) :=
      flatten [seq map (map (pair f)) (fshapes g f) | f <- focus g].
    Definition linst g (p : lprem) := kinst (unfocus p.1 g) p.2.

The translation both ways is generic:

- `lkh_gk3ch`: a premise without the focused formula is weakened
  (`liftable_sub2`);
- `gk3ch_lkh`: the focused formula is removed from a gk3c premise by the
  generic inversion `gk3ch_inv` (`unfocus_inv`, 18 lines, for every
  connective and side at once).

The 9 inversions of lk are instances of one lemma `lkh_inv`:

    Lemma inversionOR' h a b A B : lkh h A (a ∨ b :: B) -> lkh h A [:: a, b & B].
    Proof. by linv (a ∨ b, false) ([::], [:: a; b], true). Qed.

and the rules with the principal formula in front come from the table
(`lkh_rule`): `Proof. by lrule (a ⊃ b, true). Qed.`

Renamings and changed statements in iel_lk.v:

- the constructors `lkhA`, `lkhB` are lemmas (any height); `lkhIL`,
  `lkhIR`, `lkhK`, `lkOL`, `lkOR`, `lkAL`, `lkAR` (with `perm_eq`
  arguments) and `lkhStep` are gone: the front versions `lkOIL` ...
  `lkOKI` stay, with `lkPerm` and `multiStep`;
- `inversionIRh`, `inversionAR1h`, `inversionAR2h` (gk3c inversions
  added in iel_lk) are gone: `gk3ch_inv` covers them;
- imports: iel_forms iel_rules iel_gk3c (was also iel_nd iel_sc
  iel_decide).

coqwc spec/proof:

| file | before (merge of meson-iel) | after | theirs |
|---|---|---|---|
| iel_lk.v | 122/246 | 135/200 | 123/644 (permutationSCforK.v) |

Totals with the generic file counted once (spec+proof):

| set | before | after |
|---|---|---|
| sc + decide + gk3c + perm + lk, iel_forms growth included, without iel_rules.v | 1917 | 1673 |
| the same, iel_rules.v included | 1917 | 1861 |
| proof lines only, with iel_rules.v | 1274 | 1106 |

## 5. Ordinary cleaning of the other files

- iel_nd: the 12 rules of natural deduction for theories are instances of
  two liftings, `ndt1` (one premise) and `ndt2` (two premises); comments
  and 80 columns.
- generic Lindenbaum extensions in iel_rules.v, each shared by two
  files:
  - `CExtend` (classical: add the formula or its negation), on a
    structure `lcalc` (derivability, its decision, assumptions,
    weakening, case analysis on a formula and its negation, ex falso).
    iel_ndc and iel_hilbert declare their calculus as a canonical
    instance:

        Canonical ndc_lcalc :=
          @LCalc _ (fun s => ¬ s) ndc ndcb ndcP ndcA ndcW a_does_not_matter
            ndc_neg.

    and lose their own copies of `negateAll`, `single_extend`, `extend`
    and 8 lemmas; `extend_does_not_derive_imp` is a one-line corollary
    of the generic `extend_does_not_derive_cons`;
  - `IExtend` (intuitionistic: add the formula unless it derives the
    excluded one), moved from iel_fmp.  iel_semcut imported iel_fmp
    only for it (and for `ctx_sub`, `sub_ctx`, `gen_stable`); it now
    imports iel_rules and iel_decide only.
- iel_hilbert uses `rep`/`ctx` of iel_rules instead of its own copy.
- `nd_stable`, `gen_stable` moved to iel_decide (next to `ndP`, `genP`);
  `ctx_sub`, `sub_ctx` to iel_rules.
- iel_classical, iel_models: comments, 80 columns.
- iel_misc, iel_semcut, iel_fmp (beyond the move): unchanged; I found
  nothing worth changing.

Renamings: `lindenbaum_subset_helper` (iel_ndc, iel_hilbert) is the
generic `extend_sub`.

## Totals, all IEL files

coqwc spec/proof.  Before = c62011a for the files that existed there,
and meson-iel (44864f0) for iel_lk, iel_hilbert, iel_misc.

| file | before | now | theirs |
|---|---|---|---|
| iel_rules (generic) | - | 157/175 | |
| iel_forms | 77/5 | 118/48 | 477/554 (with gentree) |
| iel_nd | 141/260 | 143/255 | 183/418 |
| iel_models | 46/43 | 47/43 | 45/51 |
| iel_classical | 69/95 | 71/95 | 137/401 |
| iel_sc + iel_decide | 214/485 | 196/335 | 192/399 |
| iel_perm | 89/162 | 89/168 | 301/1358 |
| iel_fmp | 110/214 | 92/189 | 106/426 |
| iel_semcut | 59/128 | 60/128 | 47/188 |
| iel_gk3c | 141/376 | 131/257 | 116/362 |
| iel_ndc | 161/337 | 148/297 | 255/593 |
| iel_lk | 122/246 | 135/200 | 123/644 |
| iel_hilbert | 185/253 | 171/202 | 296/629 |
| iel_misc | 97/92 | 97/92 | 152/171 |
| total | 1511/2696 (4207) | 1655/2484 (4139) | 2430/6194 (8624) |

Proof lines go down by 212 (8%), specification lines up by 144 (the
generic file and its statements).  The total is almost unchanged; the
gain is in structure (one inversion, one weakening, one extension per
kind of calculus, the Require graph), not in size.

## Require graph

    iel_forms   : (mathcomp only)
    iel_rules   : (mathcomp only)
    iel_nd      : iel_forms
    iel_models  : iel_forms iel_nd
    iel_classical : iel_forms iel_nd iel_models
    iel_sc      : iel_forms iel_rules iel_nd    (iel_nd: SC <-> ND)
    iel_decide  : iel_forms iel_rules iel_nd iel_sc  (decides SC and ND)
    iel_perm    : iel_forms iel_nd iel_sc       (multiset calculus = SC)
    iel_fmp     : iel_forms iel_rules iel_nd iel_models iel_sc iel_decide
    iel_semcut  : iel_forms iel_rules iel_nd iel_models iel_sc iel_decide
                  (no longer iel_fmp)
    iel_gk3c    : iel_forms iel_rules
    iel_ndc     : iel_forms iel_rules iel_gk3c  (classical ND <-> gk3c)
    iel_lk      : iel_forms iel_rules iel_gk3c  (multiset calculus = gk3c)
    iel_hilbert : iel_rules                     (own formulas)
    iel_misc    : iel_forms iel_nd iel_sc       (iel_sc only for the
                                                 definition of unK)

The calculi (iel_sc, iel_gk3c, iel_lk) import only iel_forms, iel_rules and the
calculus they are proved equivalent to.  Before, iel_gk3c imported
iel_nd, iel_sc and iel_decide only for shared helpers.

## 6. Second cleaning pass (branch meson-iel-clean, from 32216ad)

Same rules as above: main statements and names unchanged, no Admitted,
every lemma of the IEL files (527) closed under the global context
(`Print Assumptions`), 80 columns.

### coqwc spec/proof, 32216ad -> now

| file | before | now | what changed |
|---|---|---|---|
| iel_rules | 157/175 | 191/207 | receives the shared code below |
| iel_forms | 118/48 | 124/48 | receives unK; scl1_closed shorter |
| iel_nd | 143/255 | 149/214 | nd_trans; ndW, ielToIELM, ielmToIEL instances |
| iel_sc | 165/288 | 160/263 | unK moved out; genh_inv1; nd2gen views |
| iel_decide | 31/47 | 37/54 | membership lemmas for U (used by fmp, semcut) |
| iel_models | 47/43 | 49/53 | set_model |
| iel_fmp | 92/189 | 92/167 | set_model, U lemmas |
| iel_semcut | 60/128 | 59/103 | set_model, U lemmas |
| iel_ndc | 148/297 | 113/243 | worlds and Lindenbaum now generic |
| iel_hilbert | 171/202 | 141/162 | worlds and Lindenbaum now generic |
| iel_lk | 135/200 | 145/181 | right lemmas from left ones by duality |
| iel_perm | 89/168 | 91/157 | perm_sub, sub_front |
| iel_gk3c | 131/257 | 131/260 | uses the general sub_cut |
| iel_classical, iel_misc | 168/187 | 168/187 | - |
| total | 1655/2484 | 1650/2299 | proof -185 (7%), spec -5 |

The size gain is modest; most of the work is merging copies.

### Main simplifications

1. Classical worlds once.  iel_ndc and iel_hilbert each had their own
   maximal consistent sets (`wf`, primality, `Lindenbaum`, `T_Lindenbaum`,
   `Tcons`, `Tmax`, `Tdedclos`, `prf_stable`...).  The `lcalc` structure
   of iel_rules now carries falsity and the two falsity rules, and
   `CExtend` builds the worlds once (`Section Worlds`):

       Definition wf (Y : {set S}) := ~~ lprfb (ctx Y) lbot &&
         [forall x : S, (val x \in U) ==> (x \in Y) || (lneg (val x) \in ctx Y)].

   Primality (`TUPrime`) is now derived in iel_ndc from maximality in a
   few lines.  Removed as dead after the move (present in their files):
   `extend_locally_prime`, `extend_does_not_derive_imp`,
   `lindenbaum_subset`, `U'_scl_closed_K`, `U'_scl_closed_Box`, and the
   local `prf_stable`, `ndc_neg`.

2. One transport lemma for natural deduction (iel_nd):

       Lemma nd_trans D D' G O s :
         (D = normal -> forall O' t, {subset O <= O'} -> nd D' O' (K t) ->
            nd D' O' (¬ ¬ t)) ->
         nd D G s -> {subset G <= O} -> nd D' O s.

   Weakening, IEL -> IELM and IELM -> IEL are instances:

       Lemma ndW ... Proof. by apply: nd_trans => E O' t _; apply: ndIntRefl. Qed.

3. Left/right duality in iel_lk.  `undupL` and `appendWeakeningLeft`
   are proved for any relation with left weakening, contraction and
   exchange; the right lemmas apply them to the relation with its sides
   exchanged:

       Let ent' h A B := ent h B A.
       Lemma undupR h A C B : ent h A (C ++ B) <-> ent h A (C ++ undup B).
       Proof. exact: (undupL slW' slC' pe' h C B A). Qed.

4. One inversion for single-premise left rules (iel_sc):

       Lemma genh_inv1 B x n G u : remNotK [:: B] = [::] ->
         (forall v sh, sh \in lshapes v B -> ([:: x], true, None) \in sh) ->
         x \in G -> genh n (B :: G) u -> genh n G u.

   `inversionOR1`, `inversionOR2`, `inversionIL` are one-liners on it.

5. Smaller shared pieces.
   - `bound_seq` (iel_rules): a common bound for a list of monotone
     predicates; used by `derivableP` and `maxnlist`.
   - `sub_cut` (iel_rules) replaces `sub_cat_cut`, `sub_catCA`, the old
     `sub_cut` and `rep_cat_ctx`.
   - `perm_front` and `sub_front` (iel_rules) replace the hand-made
     context inclusions of `genh_ielgmd`; `perm_sub` (iel_perm) those of
     `ielgmd_genh`.
   - `set_model` (iel_models) is the canonical model of iel_fmp and
     iel_semcut (they had the same 9-line definition).
   - `s0U`, `A0U`, `KbU`, `botU`, `unK_U`, `subfU_all` (iel_decide)
     replace repeated `scl_incl'`/`subfU` blocks in iel_fmp and
     iel_semcut, e.g.

         - have aU : a \in U by apply/sub/mem_head.
           have bU : b \in U by apply: sub; rewrite !inE eqxx orbT.
         + case/and3P=> aU bU _.

   - `unK` moved from iel_sc to iel_forms: iel_misc no longer imports
     iel_sc.
   - `wB_Lindenbaum` (ours, unused) deleted.

### Require graph now

    iel_forms   : (mathcomp only)
    iel_rules   : (mathcomp only)
    iel_nd      : iel_forms iel_rules
    iel_models  : iel_forms iel_rules iel_nd
    iel_classical : iel_forms iel_nd iel_models
    iel_sc      : iel_forms iel_nd iel_rules
    iel_decide  : iel_forms iel_nd iel_rules iel_sc
    iel_perm    : iel_forms iel_rules iel_nd iel_sc
    iel_fmp     : iel_forms iel_rules iel_nd iel_models iel_sc iel_decide
    iel_semcut  : iel_forms iel_rules iel_nd iel_models iel_sc iel_decide
    iel_gk3c    : iel_forms iel_rules
    iel_ndc     : iel_forms iel_rules iel_gk3c
    iel_lk      : iel_forms iel_rules iel_gk3c
    iel_hilbert : iel_rules
    iel_misc    : iel_forms iel_nd           (was also iel_sc)

### Not done

- iel_classical and iel_misc were read but not changed.
- The congruence inductions (`ndiWeak`, `embedding`, the cases of
  `ielgmd_genh`) keep one line per rule; collapsing them with
  `econstructor; eauto` worked badly and is not mathcomp style.
