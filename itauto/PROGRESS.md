# Progress (handover, 2026-12-26)

## State (branch itauto-mc)

- Proved solver with backjumping: src/Form.v, Lit.v, Solver.v;
  `solve_sound` closed under the global context.  Cleaned version merged
  (89f530b2, from itauto-clean d00f279a).
- Split order as itauto (first a clause with a positive literal left):
  `split_index`, `split_indexP` in Solver.v (213ac305).  Built with make,
  `make test` passes, `solve_sound` still closed.  Measured on a copy
  before the merge (bare VM run of `solve`, unary nat): PH3 2.3 s ->
  0.96 s, PH4 over 9 min -> 20 s.  The run of the full tactic on
  PH1..PH4 after the merge (bench/run.sh, CPU 2, started 13:56) was
  stopped at 13:59 for the handover without output (the grep buffers
  until the end): to redo, PH1..PH3 first.
- Tactic `itp` / `itp tac` (src/Tactic.v), tests in tests/.
- Boolean sub-language: src/BoolForm.v, src/bool.elpi, tactic `itpb`
  (tests/Bool.v).  Wiring it into `itp` (BoolForm.v before Tactic.v,
  `elpi itp_bool` once at the start of `itp`, tests/Bool.v using `itp`)
  is written but not built: ~/claudeExp/itauto-work/wire-itp-bool.patch
  (apply with `git apply` in the worktree root, then make, make test).
- Elpi scout: scout/Scout.v (timing only).
- Measurements: TRIED.md.  Timings against itauto use unary nat: not
  comparable.

## Next

1. Apply wire-itp-bool.patch, build, test, commit.
2. Number/set interface and the machine-integer instance (needed for
   any timing against itauto, O(1) key comparison; brings the Uint63
   axioms, as itauto):
   - src/Trie.v (committed, not in _RocqProject yet): binary tries on
     the bits of a key, least significant bit first.  Proved:
     `tfind_union`, `tfind_empty`, `half_eq`, `tfind_upd0` (proof
     scripts found, still `Admitted` in the file, see below);
     `tfind_upd` to do (plan: induction on the fuel f, `tfindS` to
     unfold, `half_eq` for same-parity keys).
   - Proof scripts found for Trie.v (to paste):
     - half_eq: `move=> oab; apply/eqP/eqP => [hab|-> //].` /
       `by rewrite -[a]odd_double_half -[b]odd_double_half oab hab.`
     - tfind_upd0: `case: f; case: t => [|v l r]; case: m => //= k; by case: ifP.`
       (to recheck after the restatement with tval/tleft/tright)
     - tfind_union: `elim: t1 m t2 => [|v1 l1 IHl r1 IHr] m [|v2 l2 r2] //=.`
       `by case: m => [|m]; [case: v1 | case: tfind].`
       `case: m => [|m]; first by case: v1.`
       `by case: (odd m.+1); [apply: IHr | apply: IHl].`
     - tfind_empty: `elim: t => [//|[v|] l IHl r IHr] //= /andP[el er] [|m] //.`
       `by case: (odd m.+1); [apply: IHr | apply: IHl].`
   - Draft of src/Num.v (module type NUM: keys with eqType, maps with
     find/upd/union/is_empty and their spec lemmas; instance NatNum on
     the trie): ~/claudeExp/itauto-work/Num.v.draft, not compiled.
   - Then src/NumInt.v: keys = PrimInt63 ints, the same tries walked with
     `lsr 1` / `land 1`, spec through `to_nat` (ideas from
     ~/git/FourInARow/ssr_int.v: eq instance from `eqb_spec`,
     `to_nat_lsr`, `to_nat_split`); then move Solver.v onto NUM and
     measure PH1..PH4 against itauto.

## rocq-mcp load-path problem

The server rocq-meson92-evolve does not see src/_RocqProject.  Opening
src/Solver.v gives:

    fails at "From ItautoMC Require Import Form Lit.": Cannot find a
    physical path bound to logical path Form with prefix ItautoMC.

Workaround used so far (proofs iterated in the server): src/Scratch.v
built by ~/claudeExp/itauto-work/mkscratch.sh, inlining Form.v, Lit.v
and the file being edited; single-file `rocq c` for checks.  A server
with the ItautoMC load path set explicitly is being set up.
