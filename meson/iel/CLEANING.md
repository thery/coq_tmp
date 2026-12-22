# Cleaning of the IEL transcription: induction principles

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

## Verdict so far

- The rule-table eliminator shortens the generic lemmas a lot
  (weakening, inversion, heights, decision).
- It lengthens the statements, because each constructor becomes a
  lemma.
- On sc + decide, proof lines go down by 24 and spec lines go up by 75.
- The total is not shorter.  The gain would come from reuse: the same
  `derivable`/`liftable`/`LfixP` for gk3c and lk.
- All main theorems are closed under the global context
  (gen_cut, ndgen_iff, disjunction_ND, ndP, cutElim, cutElimination).
