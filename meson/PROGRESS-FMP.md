# Finite-model completeness of IPC (phase B2) - progress

Design (own code, guided by Hagemeier & Kirst): signed subformulas of `f`
as a `finType` (`seq_sub`), a sequent is a `{set _}` of them; provability
is the least fixpoint (`fixset`) of the rules (G3-style, multi-conclusion,
no cut); a countermodel is the finite type of saturated unprovable sequents.

- [x] M1 syntax: `form` as a countType, subformulas, universe
- [x] M2 calculus: rule table, one-step operator, monotonicity, `prv := fixset`
- [ ] M3 soundness of `prv` in Prop (`asem`)
- [ ] M4 saturation: every unprovable sequent extends to a saturated one
- [ ] M5 canonical finite model and truth lemma
- [ ] M6 decision (proof or countermodel) and `fmp_complete`, no axiom
- [ ] M7 combined theorem with `icheck_sound`, file cleaning, line counts

Estimate: M1+M2 took about 1 hour (design included). M3-M7 are of similar
size each but simpler to prove; remaining estimate 2 to 4 hours (not
measured beyond M1-M2).
