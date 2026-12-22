# Finite-model completeness of IPC (phase B2) - progress

Design (own code, guided by Hagemeier & Kirst): signed subformulas of `f`
as a `finType` (`seq_sub`), a sequent is a `{set _}` of them; provability
is the least fixpoint (`fixset`) of the rules (G3-style, multi-conclusion,
no cut); a countermodel is the finite type of saturated unprovable sequents.

- [x] M1 syntax: `form` as a countType, subformulas, universe
- [x] M2 calculus: rule table, one-step operator, monotonicity, `prv := fixset`
- [x] M3 soundness of `prv` in Prop (`asem`)
- [x] M4 saturation: every unprovable sequent extends to a saturated one
- [x] M5 canonical finite model and truth lemma
- [x] M6 decision (proof or countermodel) and `fmp_complete`, no axiom
- [x] M7 combined theorem with `icheck_sound`, file cleaning, line counts

Done in [IPCFmp.v](IPCFmp.v) (381 lines with comments, 148 of them
between `Proof.` and `Qed.`), about 3 hours in all. `fmp_complete`,
`icheck_fsem`, `countermodel`: `Print Assumptions` closed. Hagemeier &
Kirst, for comparison (their Fig. 5, IEL, on top of their natural
deduction and sequent calculus): completeness 75 + 325, cut-elimination +
decidability 193 + 399 lines. Here no cut elimination is needed: the
countermodel comes from the cut-free calculus directly.
