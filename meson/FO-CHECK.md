# A first-order checker for nano and nanoi certificates (design, 23 December 2026)

Status (section 9; branch nano-complete, 25 December): the classical part
is done (`fcheck`, MesonFCheck.v, all the steps of nano's certificates,
shared ground terms; the translation nanocheck/tofcheck.elpi; the tactic
`nano`, MesonNano.v, with equality axioms and several types; axiom
`classic`).  nanoi first order has two routes: Rocq proof terms rebuilt
from the certificates (tactic `nanoi`, MesonNanoI.v, no axiom) and the
Kripke checker `ficheck` (MesonFICheck.v, nano/toficheck.elpi, axiom
`classic`).  What Rocq checks on each route, and the checks of the
merged branch: end of section 9.

Goal: every first-order proof found by `nano` (classical,
`nano/nano.elpi`) and by `nanoi` (intuitionistic, `nano/nanoi.elpi`) is
checked by Rocq. Before this design the only checkers were
propositional: `icheck` (MesonIConn.v) and `ncheck` (MesonNC.v).

## 1. One checker, two semantics

Both provers produce the same kind of proof: a non-clausal connection proof
on the formula tree, with copies of clauses (instances) and Skolem terms for
the δ positions. nanoi adds prefixes. The checker is therefore **one walk**
(the one of MesonNC.v / MesonIConn.v, extended with quantifier nodes and
terms) used twice:

| | classical (`nano`) | intuitionistic (`nanoi`) |
|---|---|---|
| nodes | α, β, literals, γ (∀¹, ∃⁰), δ (∀⁰, ∃¹) | the same |
| instance | position + term substitution | position + term substitution + prefix substitution (as `icheck`) |
| connection | atoms equal after substitution | atoms equal after substitution, ground prefixes equal (as `icheck`) |
| δ term | Skolem term `sk i args` | the same, plus its prefix; prefix constants also carry the term arguments |
| extra side condition | none | domain condition: the prefix of each Skolem term in the value of a term variable is an initial part of the variable's prefix (nanoi's `addco`) |
| semantics | Tarski, Prop-valued, domain any inhabited type | Kripke models with cumulative domains, Prop-valued |
| lemmas | facts `IConnL`/`ILem` (as in MesonIConn.v) | the same |

What is shared: syntax of terms and formulas, positions and `sub`, the
instances and their substitutions, the walk, the extension clause computed
by `isibs` (covering), the lemma facts, the Skolem interpretation lemma
(section 4), the reification and the Elpi translation of the certificates.
What differs: the prefixes and the domain condition, and the model in the
soundness proof (one world or a Kripke frame).

## 2. What a certificate must contain

Ground data only: the checker does no unification, it compares.

- For each clause instance: its position and the values of the term
  variables of the γ positions above it in the instance (σQ), as ground
  terms over the function symbols of the problem and the Skolem terms
  `sk i [t1; ...; tn]` (`i` the δ position, `tj` the values of the term
  variables in scope there). Variables left free by the search are set to
  any closed term (a constant of the problem, or a fresh `sk` of arity 0
  for an empty signature).
- nanoi: as `icheck`, the values of the prefix variables (ground prefixes);
  a prefix constant is named by its position **and the values of the term
  variables in scope** (the witness world of `(A ⇒ B)⁰` depends on them);
  Skolem terms carry their ground prefix.
- The rules: start, decomposition (α choice / β split), connection
  (reduction and extension in one rule, extension clause computed), lemma
  facts. These are `icheck`'s constructors with terms in `IConn` (the
  instance `sy` gets its term substitution).

No reduction ordering, no occurs check: the terms of the certificate are
finite ground trees, the Skolem term of a δ node names its arguments, and
the soundness argument (section 4) only needs the subterm order of the
finitely many Skolem terms that occur. (MesonIConn.v already showed that
`icheck` needs no admissibility check for prefixes.)

Elpi side: nano's certificate (`c-start`, `c-dec`, `c-ext ... I K Xs ...`)
records the clauses and their variable instances; after the search they are
bound. The translation is `toicheck`'s (positions, instances, isibs, lemma
marks), extended with terms; the lesson of 23 December applies: make a
ground copy first (Skolem terms and prefix constants carry their arguments,
a DAG; never compare them with `==` or bind them to outputs before).

## 3. The checkers and their soundness statements

```
fcheck  : form -> fcert -> bool      (* classical *)
ficheck : form -> fcert -> bool      (* intuitionistic: fcheck + prefixes + domain condition *)

Theorem fcheck_sound f t : fcheck f t ->
  forall (D : Type) (d0 : D) (I : interp D), holds I f.        (* uses classic *)

Theorem ficheck_sound f t : ficheck f t ->
  forall (K : kripke) (w : K), forces K w f.                    (* uses classic in the proof *)

Corollary ficheck_prop f t : ficheck f t -> holds I f.         (* one-world model; classic *)
```

`holds` is the meaning of the reified formula in Prop (atoms are Rocq
propositions applied to Rocq terms, as the goals meson reifies).

Plainly, about axioms:
- classical: `classic` is needed (∀ over an infinite domain is not
  decidable); meson's first-order tactic (MesonFO.v) already uses it.
- intuitionistic: `ficheck_sound` is about Kripke models, proved with
  `classic` in the metatheory. It does **not** give an axiom-free Rocq
  proof of the goal: Prop is not a Kripke model (phase B2-A, the (G∨H)¹
  step is Dummett's law), and the completeness route of phase B2 does not
  exist for first order (no finite model property; first-order completeness
  is not constructive). What the user gets for nanoi first order is (a)
  validity in every Kripke model, checked by the kernel, and (b) a
  Rocq proof of the goal with `classic` (the one-world corollary). A Rocq
  proof without axioms needs the conversion to a sequent proof term
  (DESIGN-INT.md); it is not part of this checker, and was built apart:
  nanocheck/nanoi-rebuild.elpi, used by the tactic `nanoi` (section 9,
  "nanoi first order: proof terms").

## 4. Soundness argument

The proof of MesonNC.v (classical, boolean valuation, refuted path) and of
MesonIConn.v (Kripke, realised path, worlds of ground prefixes) is kept;
what changes:

1. **Realised, in Prop.** A node is realised when it is true (polarity 1)
   or false (polarity 0) under the valuation of its instance, at the world
   of its prefix for nanoi. At a β node the path takes a realised child,
   chosen with `classic` (finite Kripke models gave a boolean choice; with
   arbitrary domains forcing is not decidable).
2. **γ nodes** (∀¹, ∃⁰): realised for all values, so the instance given by
   σQ is realised. nanoi: the value must exist at the world of the
   variable's prefix (cumulative domains): it is built from Skolem terms
   whose prefixes are initial parts (the domain condition) and from
   constants of the base world.
3. **δ nodes** (∀⁰, ∃¹) and **prefix constants**: interpreted by witnesses.
   There is no choice axiom: the certificate holds finitely many ground
   Skolem terms and prefix-constant instances. A lemma, by induction on
   this list sorted by size, gives an interpretation that maps each to a
   witness when one exists (`classic` decides existence; each step is a
   Prop `exists` elimination, allowed since the goal is `False`). Then a
   realised δ node has a realised child, as for the `pick` of
   MesonIConn.v.
4. Connections, isibs and covering, lemma facts: unchanged (the facts now
   name ground atoms: predicate, argument terms, world).

## 5. Reuse of the existing work

| piece | from | reuse |
|---|---|---|
| formula tree, positions, `sub`, kinds, `isibs`, covering, refuted path | MesonNC.v (358 lines) | extended with γ/δ nodes; same proof structure |
| prefixes, `gpre`/`lpre`, worlds `wd`, witness worlds, lemma facts `IConnL`/`ILem` | MesonIConn.v (501 lines) | kept; constants get term arguments |
| boolean valuation from `atom_dec` (`ex_val`) | MesonNC.v | not usable for quantified formulas: replaced by `classic` |
| Herbrand instances + Skolem case split in a tactic | MesonFO.v | the idea of section 4.3 (there done by `meson_skolem` case splits in generated proofs, here inside one lemma) |
| translation of certificates (ground copy, positions, instances, isibs, lemma marks) | nano/toicheck.elpi | extended with terms; a second front end for nano's certificate |
| B2-A (direct Prop proof is a no-go) | tests/IConnProp.v | tells what the intuitionistic theorem can and cannot say (section 3) |

## 6. Size (estimates, anchored on measured files)

Measured anchors: MesonNC.v 358 lines (classical propositional checker and
soundness), MesonIConn.v 501 lines (intuitionistic propositional with
lemmas), toicheck.elpi about 500 lines. The figures below are estimates by
analogy, not measurements.

| part | Rocq | Elpi |
|---|---|---|
| terms, substitution, evaluation, Skolem interpretation lemma | 150 | |
| classical `fcheck` + `fcheck_sound` (MesonNC with γ/δ, Prop path) | 400 | |
| reification of first-order goals to the reflected syntax | 50 | 150 |
| nano certificate → `fcheck` certificate | | 350 |
| intuitionistic `ficheck` + `ficheck_sound` (Kripke with domains) | 550 | |
| nanoi certificate → `ficheck` certificate (extends toicheck) | | 200 |
| total | about 1150 | about 700 |

## 7. Order

1. Terms and the Skolem interpretation lemma (shared, small, checks the
   choice-free argument first: **go/no-go** for the whole plan).
2. Classical `fcheck` + soundness; nano's translation; tests on Pelletier
   1-46 (nano's `problems.elpi`) and the nano benchmark proofs.
3. Intuitionistic `ficheck` + soundness on Kripke models with cumulative
   domains; nanoi's translation; tests on the 10 first-order theorems of
   `problems-i.elpi` and the ILTP first-order proofs of nanoi.
4. Tactic front ends (reify the goal, run the prover, check by
   reflection), classical first.

## 8. Risks

- Section 4.3 inside the reflection proof: the witness interpretation must
  be stable when later Skolem terms are added (they depend only on smaller
  terms): to be checked first (step 1).
- nanoi: cumulative domains and the domain condition: the exact form of
  Otten's condition for terms with nested Skolem terms (prefix of each
  Skolem subterm vs the variable's prefix) has to match `addco`; a
  mismatch makes certificates fail, not accept.
- Equality: TPTP problems with equality get axioms added by the
  translator (as today); no special treatment.
- Certificate size: copies multiply instances; lemma facts already avoid
  the expansion that blew up SYJ202+1.005.
- The intuitionistic result is not an axiom-free Rocq proof (section 3).
  If the user needs that, only the conversion route remains.

## 9. Progress

- **Step 1 done (go).** MesonFTerm.v (135 lines): terms `TVar`, `TFun`,
  `TSk q ts` (q the position of the δ node, ts the values of the γ
  variables above it), decidable equality, size, and `witness`: for a
  finite list of terms and a property of an interpretation at a term that
  reads the interpretation only at smaller terms, one interpretation
  satisfies it at all the terms of the list.  No axiom (induction on the
  size bound, the terms of one size updated one after the other).
  `TSk` and the size were later dropped (25 December): the Skolem terms
  are entries of the checkers' tables, the lemma `witness` is applied to
  the entries; MesonFTerm.v is now 114 lines.
- **Classical checker done.** MesonFCheck.v (665 lines at this step): first-order
  formulas `fform` (de Bruijn variables), the walk of MesonNC.v with γ
  and δ nodes (one child each), instances `(position, substitution of the
  γ positions)`, environments `envs` (γ values and Skolem terms of the δ
  nodes above), `isibs` with the covering test on environments and the
  stop rule (a path literal in the sibling: only that sibling, nanoCoP's
  step into the clause of a one-clause matrix), `fcheck`, and
  `fcheck_sound`: a checked certificate of `f` gives `holds d0 F P [::] f`
  for every domain `D`, element `d0`, functions `F` and predicates `P`.
  `Print Assumptions fcheck_sound`: `classic` only.  Not in this version:
  the lemma facts (`IConnL`/`ILem`); the translation expands nano's
  lemmas instead (added on 24 December: `FLem`, see the last item).
- What Rocq checks: the certificate against the reified formula `f`, and
  `holds f` in every Tarski interpretation.  On the TPTP benchmark, `f`
  comes from nano's TPTP translation and nothing checks that it is the
  TPTP problem; on Rocq goals the tactic `nano` (step 3, below) checks
  that `f` is the goal (conversion at `Qed`).
- **Translation of nano's certificates done** (nanocheck/, Elpi):
  `tofcheck.elpi` replays nano's numbering of the matrix on the formula
  tree (clause and δ indices to positions), then rebuilds fcheck's walk
  from nano's certificate: clause elements matched by position (matrix
  elements) or by ground literal (literals), extension clauses
  recomputed with fcheck's `isibs` and given the proofs of nano's
  e-clause (head clause, the clauses of the route below it, or nanoCoP's
  one-clause-matrix step), the γ values above an extension clause taken
  from the newest path literal below its matrix element, lemmas expanded.
  `test.sh` (Pelletier problems of nano/problems.elpi): 45 of 46 valid problems
  translated and all 45 accepted by Rocq; p38: nano finds no proof in
  120 s (not a translation failure).
- **TPTP sample: 140 of 140 accepted.** `rocq.sh` (with `bench.elpi`)
  takes the 140 problems nano proves in nanobench/results/fof64-sample-sched.txt,
  reruns nano with the schedule entry that proved each, translates, and
  compiles the Rocq file (`vm_compute` of `fcheck`), each under
  `ulimit -v 4000000`, `nice -n 19` (`make tptp-check`).  Results, Rocq
  9.2.1 (nanocheck/tptp-check.txt): 140 accepted, 0 rejected, 0 without
  certificate (the file of the last run, with `FLem`: last item of this
  section).  Conversion (nano search + translation + printing): 258 s
  in all, at most 45 s (CSR050+2), at most 614 MB (LAT356+1).  Rocq check:
  306 s in all, median 1.2 s, at most 42 s (CSR050+2), at most 1147 MB
  (SCT171+6).
  (An earlier run on Rocq 9.1.1 gave the same 140/140.)
  A first run timed out (60 s) on the translation of 5 large problems
  (CSR050/054/056/066+2, SCT171+6): positions built by appending to
  the end and lists appended along formulas of depth above 1000 made
  it quadratic; fixed (positions kept reversed, accumulators).
- nanoCoP's step into a one-clause matrix (nano's new `ext` rule):
  covered by the stop rule of `isibs` and by `step-ext` in the
  translation.  GRP644+1 and SEU341+1 are accepted, but no final
  certificate of the 140 uses the rule: with the rule removed from a copy
  of nano, nano returns the same certificate for all 140 (the rule fires,
  in GRP644+1 and SEU341+1, only in branches the search abandons).  So
  this case of the checker and of the translation is not tested (tested
  on 24 December, see the last item).  Not covered: the step when the
  matrix is not a whole β child of the deepest β node separating it from
  the connected literal (the sibling then has other elements, which nano
  does not prove); it would need a rule `FBeta` with one child (added on
  24 December: `FBetaOne`).
- **Step 3: the tactic `nano` done** (MesonNano.v).  On a first-order
  goal (with the facts `nano [h1; ..; hn]` as premises) the Elpi side
  reifies the goal into `g : xform` (`fform` with ¬, ⇔, ⊤, ⊥) and an
  interpretation: the domain `D` (the type of the quantifiers; one type
  only), an element `d0` (a variable of type `D` of the context or of
  the section), tables `F`, `P` of the symbols (a symbol is a head with
  its arguments outside `D`, applied to its arguments in `D`); runs nano
  (nano-core.elpi + nano.elpi, settings `[cut, comp 7]`), translates the
  certificate with `tofcheck.elpi` (symbols given by number: `pa`, `fa`,
  `fcert-syms` returns the tables) and refines the goal with
  `nanof_sound kt kf g c _ D d0 F P h1 .. hn`; the remaining goal
  `fcheck (nanof kt kf g) c` is closed by `vm_compute`.  `nanof` reads
  `g` as nano reads its input (¬A = A ⇒ ⊥, A ⇔ B = (A ⇒ B) ∧ (B ⇒ A),
  ⊤ = kt ⇒ kt, ⊥ = kf ∧ ¬kf), `nanof_holds`: same meaning in every
  interpretation.  `make` puts nano's files and tofcheck.elpi in one
  file (nanocheck/nano_rocq.elpi): Rocq-Elpi does not resolve nano's
  `accumulate nano-core.`
- What the kernel checks, at `Qed`: the goal is convertible to
  `A1 -> .. -> An -> G` = `xholds d0 F P [::] g` (unfolding `xholds`,
  `teval` and the tables), `fcheck` (by `vm_compute`), the proofs of
  `nanof_sound`, `nanof_holds`, `fcheck_sound` (several types:
  `sholds`, `nanom_sound`, `relm_agree`).  `Print Assumptions`
  (drinker, Pelletier 48): `Classical_Prop.classic` only.  Not trusted:
  the reification, nano's search, the translation.  Trusted: the
  kernel, its virtual machine (`vm_compute`) and the axiom `classic`.
- Tests (tests/Nano.v, tests/NanoPelletier.v, built by make).
  Pelletier 1-46 as Rocq goals on a type `T` with an element `t0`,
  uninterpreted symbols (generated from nano/problems.elpi by
  nanocheck/pelletier.elpi): 45 of 46 proved, p38 not (nano finds no
  proof, as before).  Times (rocq compile -time, load about 5): `nano`
  2.24 s for the 45 (search, translation, refine, vm_compute), at most
  0.43 s (p34); `Qed` 0.38 s in all, at most 0.14 s; the file 3.6 s,
  450 MB.  Others: the drinker, facts given as hypotheses, an atom with
  an argument outside the domain (`R x 3`).
- Equality: the checker has none; `x = y` is an atom (the predicate
  `@eq T`).  The tactic adds the equality axioms when the goal or the
  facts have `@eq T` on the domain, as `meson` does (MesonFO.v,
  `eq-axioms`): reflexivity, `x = y -> x = z -> y = z`, the congruence
  of each function and predicate symbol in each argument, Rocq lemmas
  with their proofs given as premises (so nothing new is trusted).
  Pelletier's problems with equality, tests/Nano.v, no fact given: 48,
  51, 52, 54, 56, 58, 61 proved (7 of 9); 49 and 53 not: with the same
  axioms (nanobench, nanorun -noeq -max-steps), no proof within 10^7
  extension steps for either (p48: found at step 105,908); earlier
  runs bounded by time, not tests: no
  proof; tried up to 300 s and 120 s, not a test).  Times (rocq compile
  -time, load about 9): `nano` 8.6 s (p48; 0.46 s with the two facts
  `eq_sym`, `eq_trans` alone), 0.16-0.95 s for the others.
- Several types (MesonPrep.v, `sholds`; until 25 December `nanos_sound` in MesonNano.v and `relf` in MesonPrep.v, now removed): the
  sorts are the types of the quantifiers and of the equalities; the
  domain is `{i & S i}` (`S` the table of the sorts), a quantifier over
  `S i` is guarded by the predicate `base + i` ("of sort i", `guardP`),
  the symbols read their arguments in their sorts (`sbind`, which
  computes on numerals), and each function symbol has its typing axiom
  `forall x1 .. xn, of sort o (f x1 .. xn)`, a premise proved by
  `erefl`.  `relf_holds`: the many-sorted meaning `sholds` of a formula
  is the one-sorted meaning of its relativisation when `base + i` is "of
  sort i"; no well-sortedness check is needed (a quantified variable is
  an element of its sort by the guard).  Empty sorts are allowed: when
  no element is known, the sort `unit` is added for `d0`.  Tests
  (tests/Nano.v): 6 goals over 2-3 types (A and B, nat and bool, lists
  and their elements, equality on nat and bool, a left inverse with no
  element known).
- Lighter guards (MesonPrep.v: `relm`, `cast`, `wsf`, `relm_agree`;
  MesonNano.v: `nanom_sound`; reading in prep/elpi/types.elpi): a sort with an element in
  the list `E` (an element known) has no guard; its symbols read their
  arguments through `cast s`, which sends an element of another sort to
  the element of `E` of sort s; only the functions into the other sorts
  keep typing axioms.  This erasure needs the formula to be well sorted
  (a variable of sort i only at argument positions of sort i, a guard
  atom only on a term of a sort without element): `wsf`, a boolean
  computed with `fcheck` (`wsf .. && fcheck ..`).  `relm_agree`: for a
  well-sorted formula, the many-sorted meaning is the meaning of `relm`
  in environments that agree up to `cast`; no axiom (the axiom of
  `nanom_sound` is `fcheck_sound`'s `classic`).  `nanos_sound` (every
  sort guarded) is removed; `relf_holds` is used by nanoi
  (MesonNanoI.v: `nanois_sound`).
- The element `d0` (one type): a variable of the context or of the
  section, a constant of the goal, a constructor without argument;
  variables over a sort at the head of the goal (`forall P Q : Prop`)
  are introduced first (mathcomp's `contra_not`, which failed with "no
  element of Prop in the context": Prop was taken as the domain).
- nanoCoP's step into a one-clause matrix (nano's second `ext` clause):
  still no final certificate found that uses it.  Searched by comparing
  nano's certificate with that of a copy of nano without that clause, on
  small formulas built around the shape the rule needs (a clause whose
  first element is a one-clause matrix with a variable, `(∀x. a x) ∨ l`
  as a hypothesis or `(∃x. a x) ∧ l ∧ k` in the goal, with hypotheses
  that make a subgoal connect to the later literal): 230 + 80 valid
  formulas from two exhaustive families and 52 from 700 random ones,
  plus about 15 crafted by hand: the same certificate every time (the
  rule fires, but the proofs found close the literal otherwise).  So
  that case of `isibs` and of the translation is still not tested (see
  the last item: found by hand on 24 December).
- **All of nano's steps in fcheck (24 December, branch nano-fcheck-gaps).**
  - Lemmas: `FLem i j z` (MesonFCheck.v, `lemok`, `lemok_onF`).  The
    literal is the same (polarity, ground atom) as the literal at `z` in
    the instance of the entry `i` of the path (`0`: the literal itself);
    at the beta node `b` at depth `j` of `z`, `z` lies on the side the
    path prefers and the entry on the other side, and from that side down
    to `z` there are only beta nodes, δ nodes and negations.  The path is
    no longer "the first realised child": a certificate comes with the
    list `o` of the beta nodes where the path prefers the second child
    (`fcheck f o t`), so that the preferred side is the one nano proves
    first (nano orders the elements of a clause by number of paths).
    Soundness: an entry of the path on the other side means the preferred
    side is not realised, so neither is the literal at `z` (nor the
    literal closed, the same one).  The proof of the literal at `z` is not
    used: the step is a reference, not a copy.  The translation
    (`lemma-ref`) looks for `z` among the elements of the clause where
    nano recorded the lemma and for the entry among the path; nano's
    certificates of several elements with the same literal are given in
    nano's order of the elements (`pick-dup`, `nano-elems`); a lemma
    without a fitting `FLem` step is expanded as before, and all lemmas
    of a problem are expanded when the sides they need at a beta node
    disagree (`prefer`).
  - nanoCoP's step into a one-clause matrix: found in final certificates
    by hand (nanocheck/gaps.elpi): `g6` (start clause `[(∃x. a x), l]`,
    without variables and on the path: a new copy is refused, the step
    takes a new copy of the clause of `(∃x. a x)`), checked by the stop
    rule of `isibs` as designed.
  - The same step when the matrix is not a whole child of a beta node
    (`g7`, start clause `((∃x. a x) ∧ m) ∧ (l ∧ k)`): `FBetaOne d t`
    proves only the child `d` of a beta node when a literal of the path
    lies there with the same environment (`has (cov ..) path`, as the
    stop rule of `isibs`); the translation uses it when proving both
    children fails.  Before, `g7` had no translation.
  - `fcheck_sound` reproved for the new rules and the preferred sides;
    `Print Assumptions`: `classic` only (MesonFCheck.v 665 → 820 lines,
    tofcheck.elpi 604 → 773).  The tactic `nano` passes `o`.
  - Tests: tests/FCheck.v (certificates of `g6`, `g7`, `g7b`, and two
    rejected ones: the lemma of `g7b` without `o`, `FBetaOne` without a
    literal of the path); tests/Nano.v (`g6`, `g7`, `g7b` by the tactic,
    the certificates of `g7` and `g7b` checked to contain `FBetaOne` and
    `FLem`); nanocheck/test.sh: 48 of 48 accepted (Pelletier 45, p38
    still a timeout of nano, and `g6`, `g7`, `g7b`).  On the Pelletier
    problems nano's certificates have 11 lemma steps (p12 2, p17, p24,
    p27, p39, p40, p41, p42 3), all 11 now `FLem` steps; the certificates
    are 41,908 → 39,857 characters in all (−4.9%): p41 −503, p12 −435,
    p40 −434, p24 −431, p39 −172, p42 −87, p27 +11.
  - TPTP sample (nanocheck/tptp-check.txt, `make tptp-check`, the same
    140 problems and settings as above): 140 of 140 accepted.  nano's
    certificates of 37 problems have lemma steps, 96 in all: all 96 are
    `FLem` steps, none expanded, no disagreement on the preferred sides
    (2 problems need a non-empty `o`).  Certificates (the `c_p`
    definitions) 991,094 → 891,861 characters in all (−10.0%), 36
    problems changed: GEO222+2 76,023 → 35,404, KRS155+1 70,914 →
    34,701, COM007+1 25,846 → 16,859; 3 grow, GRP644+1 6,962 → 10,941
    (13 `FLem` steps, each a deep position, where the expanded proofs
    were short), SEU240+1 +639, LAT356+1 +576.  Times (not pinned, load
    5-15 from other jobs, so only indicative): conversion 239 → 258 s,
    Rocq 291 → 306 s in all, at most 42 s in both runs (same machine,
    the baseline run being the translator of the commit before).
    `FBetaOne` and the one-clause step appear in none of the 140 final
    certificates (as before for the step: it is tested by `g6`, `g7`).
- **nanoi first order: proof terms (branch nanoi-fcheck).** Not the
  Kripke checker of sections 3-4 (it needs `classic`, see section 3; it is
  built separately in branch nanoi-ficheck), but the conversion to a proof
  term that section 3 mentions. `nanocheck/nanoi-rebuild.elpi` reads
  nanoi's certificate (values of the term variables of each clause copy,
  Skolem terms) and searches an intuitionistic sequent proof of the goal
  (G3 invertible rules, Dyckhoff for left implications, LJ with
  contraction for (∀x.A)→B) whose γ instances are only those values and
  which keeps only the subformulas the certificate connects; it builds
  the Rocq proof term as it goes and the kernel checks it at `Qed`.
  `Print Assumptions`: closed. Trusted: the kernel only. Results: the
  46 problems of nano/problems-i.elpi (tests/NanoIProblems.v): 28 valid
  proved (10 first order), 18 invalid refused; ILTP v1.1.2, the 153
  problems nanoi proves among the 200 of nanobench/lists/iltp-fo-sample.list:
  153 proved by the tactic in Rocq, 145 of them first order
  (nanobench/rocqfo.sh, nanobench/results/nanoi-rocqfo-sample.txt; numbers
  in README.md and nano/doc/nanoi.typ). The rebuild is a bounded search,
  so a certificate may fail to rebuild ("the proof is not rebuilt"): none
  of these does.
- **Intuitionistic checker done (24 December).** MesonFICheck.v:
  `ficheck`, with prefixes, prefix substitution, the domain condition on
  Skolem terms and an object table (key: node, values of the
  quantifiers above it, ground prefix before it; ground prefixes are
  objects, keys refer only to earlier objects); `ficheck_sound`: a
  checked certificate of `f` gives `forces w [::] f` at every world of
  every Kripke model with cumulative non-empty domains (Prop-valued
  forcing); `ficheck_holds`: the one-world model gives `holds d0 F P
  [::] f`. `Print Assumptions` of both: `classic` only. The objects'
  values come from `witness` (MesonFTerm.v); the path argument is that of
  `fcheck_sound`. No lemma rule, no stop rule: the translation expands
  nanoi's lemmas.
- Translation: nano/toficheck.elpi (nanoi's certificate → `ficheck`
  certificate). A prefix variable's value is read as a string (each
  constant keyed by the prefix before it); ground terms are hash-consed
  into the object table (entries `OApp g us` beside the Skolem entries
  `OSk`; a ground term is an entry index, so `ficheck` compares terms by
  index and computes the domain condition once per entry), and nanoi's
  values are converted once per shared subterm (memo probed by
  unification, after binding the variables nanoi leaves free). Tests: f01-f10 of
  nano/problems-i.elpi all accepted (d01-d07: nanoi finds no proof);
  the 153 first-order problems nanoi proves in its 200-problem ILTP
  sample (nanobench/results/nanoi-fo-sample.txt): **153 accepted, 0
  rejected, 0 without certificate** (nanobench/rocqfi.sh, `make
  tptp-ficheck`, results nanobench/results/nanoi-fo-ficheck.txt; one job
  pinned to an E-core): conversion 122 s in all, Rocq 292 s in all,
  median 1.09 s, at most 29.2 s (SYJ002+1.019). SYJ018+1 (values
  x(k+1) = f(x_k, x_k), 17 distinct subterms, 2^16 nodes as trees), same
  core, before and after the shared terms: conversion 30.0 s / 2333 MB →
  2.7 s / 118 MB, Rocq 489.8 s → 1.3 s. Details: nano/doc/nanoi.typ.
- What Rocq checks: the printed certificate against the printed formula
  `f` (`vm_compute` of `ficheck`), hence `f` forced in every Kripke model
  with cumulative domains and true in Prop. Not checked (untrusted):
  nanoi's search, the TPTP translation, toficheck.elpi; that `f` is a
  Rocq goal (the tactic `nanoi` proves goals by the rebuilt proof terms
  instead, see the item "nanoi first order: proof terms"). Trusted: kernel, VM, `classic`.
- **Shared ground terms (24 December, branch nano-equality).**  nano's
  terms are DAGs: from `p(c, z0)` and `∀x n. p(x, n) ⇒ p(f(x, x), s(n))`,
  the witness of `∃y. p(y, s^k(z0))` has k distinct subterms but 2^k
  nodes as a tree, and the checker compared trees.
  - MesonFCheck.v: a certificate is `(objs, t)`, a table `objs` of
    entries (`OSk q e`: the Skolem term of the δ node at `q`, `e` the
    values of all quantifiers above it; `OApp g us`: the symbol `g`
    applied to `us`) and the walk `t`; ground terms (`gterm`) are `GDef`
    or `GObj j`, an index in the table; an entry refers only to earlier
    ones (`wf_obj`).  Terms are compared by index (`gsame` looks up each
    application in the table); the leaves (`FTrue`, `FConn`, `FLem`)
    check that the δ entries of the environments they compute are in the
    table (`gok`).  Soundness: the entries get their values one after the
    other (`witness` over the indices, `Wobj`).  `fcheck_sound`,
    `nanof_sound`, `nanom_sound`: `Print Assumptions` shows `classic`
    only.
  - tofcheck.elpi: the table is an open list extended in place (entries
    of abandoned branches go away on backtracking), terms are interned
    from nano's DAG with a memo, δ positions are kept reversed in the
    keys (printed forward).
  - The first version (a second pass `fsk_el` collecting the
    environments, the table in an Elpi safe) was about twice as slow on
    the large problems (unpaired run, CSR050+2 over the 60 s conversion
    limit); removing the pass on both sides brought it back.
  - Tests: make (tests/FCheck.v, tests/Nano.v, tests/NanoPelletier.v),
    nanocheck/test.sh 48 of 48 accepted.
  - TPTP sample, paired run (for each problem the translator and checker
    of the commit before (db74bc05~1), then the new ones, one after the
    other, pinned to CPU 8, CPU seconds): 140 of 140 accepted by both.
    Conversion 294.8 → 301.7 s in all (+2.4%), Rocq 335.0 → 331.4 s
    (−1.1%); per problem the ratio new/old of conversion + Rocq is 0.92
    to 1.17 (SWV094+1 and NLP004+1 1.17, SET974+1 0.92); at most
    CSR050+2: conversion 50.3 → 48.6 s, Rocq 48.7 → 46.6 s.
  - The f(x, x) family above (nano, empty settings, same paired run, CPU
    seconds, peak MB; limit 4 GB):

    | k | conversion old | new | Rocq old | new |
    |---|---|---|---|---|
    | 12 | 1.2 s | 0.4 s | 9.1 s, 524 MB | 1.1 s, 319 MB |
    | 13 | 2.3 s | 0.4 s | 17.3 s, 675 MB | 1.1 s, 325 MB |
    | 14 | 4.4 s | 0.5 s | 34.0 s, 1003 MB | 1.1 s, 331 MB |
    | 15 | 8.8 s | 0.6 s | 71.2 s, 1732 MB | 1.2 s, 337 MB |
    | 16 | 18.7 s | 0.8 s | 153.5 s, 3216 MB | 1.2 s, 343 MB |
    | 17 | 35.2 s | 1.4 s | out of memory after 146.6 s | 1.2 s, 349 MB |
    | 18 | 74.8 s | 2.4 s | out of memory after 171.2 s | 1.2 s, 355 MB |

    The old check doubles with k; the new Rocq check stays at 1.1-1.2 s
    (mostly loading the libraries), its certificate 3.9 kB at k = 16
    (old: 3.8 MB).  The new conversion still grows (0.4 → 2.4 s), from
    nano's search and the translation of its certificate, not measured
    apart.  SYJ018+1 (FOF, classical, nano proves it): old conversion
    13.3 s, Rocq out of memory after 125.9 s; new 0.6 s and 1.2 s.
  - nanocheck/tptp-check.txt rerun with this version (nanocheck/rocq.sh
    pinned to CPU 8, wall seconds): 140 of 140 accepted, conversion
    307 s, Rocq 334 s in all, at most 47 s (CSR050+2).
- **Merged branch nano-complete (25 December).**  nanoi-regress,
  nano-perf, nano-fcheck-gaps, nano-erase, nano-docs, then nanoi-fcheck,
  nanoi-ficheck, nanoi-faithful, nanoi-speed (a0387c56) and
  nano-equality (08c20424).  What Rocq checks, per route, with
  `Print Assumptions`:
  - nano (classical): `fcheck` of the certificate by `vm_compute`, then
    `fcheck_sound` / `nanof_sound` / `nanom_sound`: `classic` only.
  - nanoi, propositional: `icheckp` of the certificate by `vm_compute`
    (with the positions of its `IBetaS` nodes), then `icheckp_sound` and
    `fmp_complete` (`nanoi_propp_sound`): no axiom.
  - nanoi, first order, tactic `nanoi`: the rebuilt proof term, checked
    by the kernel: no axiom (closed for each lemma below).
  - nanoi, first order, `ficheck`: `ficheck` by `vm_compute`, then
    `ficheck_sound` / `ficheck_holds`: `classic` only.  The checked
    formula is the printed one: no tactic ties it to a Rocq goal (since
    then: the tactic `nanoi_kripke`, below).
  - Not checked on any route (untrusted, they can only make a check
    fail): the searches, the TPTP translation, the reification, the
    translations (tofcheck, toicheck, toficheck) and the rebuild.
  Checks of the merged branch (one run each, not pinned, load 7 to 13):
  nano/test.sh 57 ok and p38 out of its 60 s, the same with SEARCH=1;
  nano/testi.sh 46/46, the same with SEARCH=1; nanocheck/test.sh 48/48;
  tests/NanoI.v, NanoIFO.v, NanoIProblems.v: 41 lemmas by the tactic, all
  closed (including the 5 formulas of nano/lemma-test.elpi, whose
  certificates use `IBetaR`, `IBetaF`, `IBetaS` and `INth`);
  icheck-test.elpi (18) and lemma-test.elpi (5) Rocq files accepted;
  ficheck-test.elpi: f01-f10 accepted; ILTP v1.1.2: the 21 propositional
  sample proofs by rocqi.sh 21/21, each lemma closed; the 153
  first-order sample proofs by rocqfo.sh 153/153, each lemma closed, and
  by rocqfi.sh (ficheck) 153/153; TPTP: the 140 nano proofs of the FOF
  sample by nanocheck/rocq.sh 140/140 (conversion 344 s, Rocq 319 s in
  all, at most 45 s, CSR050+2); nanobench/tracei-tests.sh 55 runs SAME,
  JNKS1751+1 stage 3 a prefix of nanoCoP-i's trace (both stopped by the
  120 s limit, as expected there).
  Fixes needed by the merge itself: toficheck.elpi called the two-argument
  `flat` of nanoi-core that nanoi-speed made three-argument (all 153
  ficheck conversions failed before the fix); the list append `app` of
  nano-core and nanoi-core clashed with Rocq-Elpi's term constructor
  `app` in MesonNano.v (renamed `app-list`); the tactic `nanoi` used
  `icheck`, now `icheckp` (new constructors of nanoi-speed).
- **Tactic nanoi_kripke (25 December).**  MesonNanoIKripke.v: the goal
  is reified as for `nanoi` (nanocheck/nanoi-reify.elpi, split out of
  nanoi-rebuild.elpi and shared) into `g : xform` and symbol tables,
  nanoi searches, nano/toficheck.elpi translates (symbols named through
  the new hook `sym-app`), and `nanoik_sound` (from `ficheck_holds`)
  closes `xholds d0 F P [::] g` from `ficheck (fixf g) c` by
  `vm_compute`.  What Rocq checks: the conversion of the goal, `ficheck`,
  the soundness proofs; axiom `classic` alone.  Not checked: the
  reification, the search, toficheck.  Tests: tests/NanoIKripke.v (13
  lemmas: f01-f10, facts, a propositional goal, the shared-term witness
  with k = 12; d01-d07 refused), each `classic` alone.  ILTP sample (the
  153 nanoi proofs of nanobench/results/nanoi-fo-sample.txt), rocqfo.sh
  with `TACTIC=nanoi_kripke`, one run, not pinned, load 9 to 12: 153/153
  accepted, `classic` alone for each, median 1.4 s, at most 31 s
  (SYJ002+1.019), 454 s in all (nanobench/results/nanoi-fo-kripke.txt);
  SYJ018+1 5.5 s against 27 s by the tactic `nanoi`.
