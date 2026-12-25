# meson: literature notes (14 December 2026)

## Benchmarks used for MESON / metis inside interactive provers

- J. Hurd, "First-order proof tactics in higher-order logic theorem
  provers" (STRATA 2003), https://www.gilith.com/papers/metis.pdf
  - Problem sets: TPTP 2.4.1 "unsatisfiable" (2752 problems, 60 s);
    uHOL and HOL: all 3679 subgoals proved by MESON when building HOL4
    Kananaskis-0 theories + probability theory + Miller-Rabin (5 s each).
  - The page that hosted them (cl.cam.ac.uk/~jeh1004/research/problems/)
    now redirects to his home page: gone.
  - Still available: metis repository https://github.com/gilith/metis
    (MIT), file src/problems.sml: 179 problems: Pelletier 1-17
    (propositional), 18-60 (first order), Gilmore, Los, steamroller,
    equality problems, TPTP samples, and 27 real "HOL subgoals sent to
    MESON_TAC" (first order with equality). Plan: translate them into
    Rocq (Prop, as written) with a small OCaml program; propositional ones
    in the bench now, first-order ones kept for level 2.
- J. Harrison, "Optimizing proof search in model elimination" (CADE
  1996), https://www.cl.cam.ac.uk/~jrh13/papers/me.html: whole TPTP;
  per-problem results in me-results.txt.gz on that page.
- C. Kaliszyk, J. Urban, J. Vyskocil, "Certified connection tableaux
  proofs for HOL Light and TPTP" (CPP 2015), https://arxiv.org/pdf/1410.5476
  - leanCoP in OCaml inside HOL Light, proofs reconstructed like MESON.
  - Sets: 872 MESON-solved HOL Light subgoals (splitting removed, 5 s):
    leanCoP +11 % over MESON; 1556 HOL(y)Hammer goals (5 s): +45 % over
    Metis; 7036 TPTP 6.0.0 FOF problems (10 s).
  - Their download page (cl-informatik.uibk.ac.at/users/cek/cpp15) is 404.

## Proof formats for connection / tableau proofs

- No settled standard until recently:
  - J. Otten, G. Sutcliffe, PAAR 2010: proposal to write tableau and
    connection proofs in TPTP syntax,
    https://www.cs.miami.edu/home/geoff/Papers/Conference/2010_OS10_PAAR-90-100.pdf
  - AReCCa 2023: leanCoP and Connect++ each use their own syntax; proposes
    a better one, https://ceur-ws.org/Vol-3613/AReCCa2023_paper6.pdf
- G. Sutcliffe, S. B. Holden, M. Baksys, "The TPTP Format for Clausal
  Connection Tableaux" (2025), https://ceur-ws.org/Vol-4241/short2.pdf
  - Same calculus as ours: start, extension (clause), reduction (literal
    on the path), connection (closes a branch), plus lemma /
    lemma_extension. One explicit TPTP line per node, with literal
    positions (t2:1) and parents. Example:
      cnf(t2,plain, ~q(b) | ~p(c) | ~r,
          inference(extension,[status(thm),parent(t1:1)],[c2])).
      cnf(t8,plain, $false,
          inference(reduction,[status(thm),parent(t6:2)],[t6:2,t1:1])).
  - Produced by Connect++ (C++, first order with equality,
    https://www.cl.cam.ac.uk/~sbh11/connect++.html); checked by TPTP's
    GDV (re-proves each step with trusted ATPs, not a kernel).
  - Our certificate (Red | Ext k ts, positions implicit by tree order, no
    lemmas) is the minimal version of this; conversion both ways is easy.
    Possible later step: read Connect++ proofs in this format and check
    them with our reflexive checker (a small Sledgehammer).
- Foundational Proof Certificates (D. Miller et al., Parsifal, Inria):
  one framework for many proof styles, classical and intuitionistic,
  checker in lambda-Prolog.
  - Z. Chihani, D. Miller, F. Renaud, CADE 2013,
    https://www.lix.polytechnique.fr/~dale/papers/cade2013.pdf
  - M. Manighetti, D. Miller, A. Momigliano, "Two Applications of Logic
    Programming to Coq" (TYPES 2020, LIPIcs 188),
    https://momigliano.di.unimi.it/papers/2app.pdf, code
    https://github.com/proofcert/fpc-elpi: Elpi checker for first-order
    intuitionistic logic; an external prover's certificate guides Elpi,
    which elaborates a full Coq proof term for the kernel (no soundness
    theorem, large terms, unlike our reflection). Certificates may omit
    quantifier instances (recovered by unification). Reference for the
    intuitionistic version.

## Conclusion for meson

Keep our tiny reflexive format for meson itself. Support the 2025 TPTP
format later for import/export (Connect++). Look at Miller's FPC work for
the intuitionistic version.

## Intuitionistic version (22 December 2026, for DESIGN-INT.md)

Read (text checked): Otten 2005, Otten 2008, Otten 2016, Otten 2021,
Besson 2021, Kunze 2016, Rocq's `Stdlib/rtauto/Rtauto.v`. The others were
checked from their bibliographic records only (the abstract at most).

Connection calculi with prefixes (Otten):
- J. Otten, "Clausal Connection-Based Theorem Proving in Intuitionistic
  First-Order Logic", TABLEAUX 2005, LNAI 3702, pp. 245-261,
  https://www.leancop.de/papers/ileancop_tab05.pdf. Prefixed clausal matrix
  (Table 2), σ<-Skolemization of term and prefix constants (Def. 10), so the
  reduction ordering is checked by the occurs check plus a domain condition
  (Lemma 1); clausal characterisation (Thm 3); prefixed connection calculus
  (Fig. 4); prefix unification rules R1-R10 (Table 3); ileanCoP (Fig. 5).
  Intro: "For intuitionistic logic a validity-preserving clausal form does
  not exist".
- J. Otten, "leanCoP 2.0 and ileanCoP 1.2: High Performance Lean Theorem
  Proving in Classical and Intuitionistic Logic", IJCAR 2008, LNAI 5195,
  pp. 283-291, https://www.leancop.de/papers/leancop20_ijcar08.pdf. Lemma rule
  with identical literal and prefix (Fig. 2).
- J. Otten, C. Kreitz, "T-String-Unification: Unifying Prefixes in
  Non-Classical Proof Methods", TABLEAUX 1996, LNAI 1071, pp. 244-260 (the
  prefix unification; cited from Otten 2005).
- J. Otten, "Non-clausal Connection-based Theorem Proving in Intuitionistic
  First-Order Logic", ARQNL 2016, CEUR-WS Vol-1770 (starts p. 9),
  https://ceur-ws.org/Vol-1770/ARQNL2016_paper1.pdf. nanoCoP-i: prefixed
  non-clausal matrix (Table 1), calculus (Fig. 1: start, reduction,
  extension with e-clauses and β-clauses, decomposition), prefix unification
  (Fig. 2). Says non-clausal proofs "can be more easily translated into
  sequent proofs" than ileanCoP's.
- J. Otten, "Non-clausal Connection Calculi for Non-classical Logics",
  TABLEAUX 2017, LNCS 10501, pp. 209-227 (record only).
- J. Otten, "The nanoCoP 2.0 Connection Provers for Classical, Intuitionistic
  and Modal Logics", TABLEAUX 2021, LNCS 12842, pp. 236-249,
  https://www.otten1.de/papers/nanocop20iM_tab21.pdf. ILTP v1.1.2 first-order
  (2550 problems, 100 s): ileanCoP 1.2 782, nanoCoP-i 2.0 839, Slakje 1019
  (slow reconstruction). Proof output section 3.6.
  Provers: https://jens-otten.de/provers.html, https://www.leancop.de.
- L. Wallen, Automated Deduction in Nonclassical Logics, MIT Press 1990 (the
  matrix characterisation; cited from Otten).

From matrix proofs to sequent proofs and proof assistants:
- S. Schmitt, C. Kreitz, "Converting non-classical matrix proofs into
  sequent-style systems", CADE-13 1996, LNAI 1104, pp. 418-432.
- C. Kreitz, S. Schmitt, "A uniform procedure for converting matrix proofs
  into sequent-style systems", Information and Computation 162(1-2):226-254,
  2000 (record and abstract only).
- S. Schmitt, L. Lorigo, C. Kreitz, A. Nogin, "JProver: Integrating
  connection-based theorem proving into interactive proof assistants",
  IJCAR 2001, LNAI 2083, pp. 421-426 (abstract: sequent-style proof objects,
  NuPRL).
- F. Kunze, "Towards the Integration of an Intuitionistic First-Order Prover
  into Coq", HaTT 2016, EPTCS 210, pp. 30-35, https://arxiv.org/abs/1606.05948.
  Proposes nanoCoP-i search, then the Schmitt-Kreitz conversion. Says the
  clausal-to-non-clausal translation of ileanCoP was never implemented, and
  argues against reflection for first-order terms (dependent types; checking
  a certificate is about as hard as producing the sequent proof).
- G. Ebner, "Herbrand constructivization for automated intuitionistic
  theorem proving", TABLEAUX 2019, LNAI 11714, pp. 355-373 (Slakje; cited
  from Otten 2021).

Intuitionistic provers in Rocq, and others:
- F. Besson, "Itauto: An Extensible Intuitionistic SAT Solver", ITP 2021,
  LIPIcs 193, 9:1-9:18, doi:10.4230/LIPIcs.ITP.2021.9. Decidable atoms
  declared by type classes (`DecP1`, `DecP2`), the decidability flag
  propagated through the connectives, a decidable conclusion proved by
  contradiction (`intro_impl`, section 2.2.3). It is the precedent for the
  mixed setting.
- rtauto (P. Corbineau), Rocq Stdlib `rtauto/Rtauto.v`: LJT proof
  certificates checked by reflection, `Reflect` theorem, no axiom (410
  lines). It is the model for the level 1-int checker.
- P. Corbineau, "First-Order Reasoning in the Calculus of Inductive
  Constructions", TYPES 2003, LNCS 3085, pp. 162-177 (`firstorder`).
- R. Dyckhoff, "Contraction-free sequent calculi for intuitionistic logic",
  J. Symbolic Logic 57:795-807, 1992 (LJT/G4ip, basis of `tauto`).
- K. Claessen, D. Rosén, "SAT Modulo Intuitionistic Implications", LPAR-20
  2015, LNCS 9450, pp. 622-637 (intuit).
- S. McLaughlin, F. Pfenning, "Imogen: Focusing the Polarized Inverse Method
  for Intuitionistic Propositional Logic", LPAR 2008, LNCS 5330, pp. 174-181.

Excluded middle on some atoms:
- H. Ishihara, "Classical propositional logic and decidability of variables
  in intuitionistic propositional logic", LMCS 10(3), 2014,
  https://arxiv.org/abs/1405.0091 (abstract only): which excluded-middle
  instances for variables are enough.
- S. Negri, J. von Plato, Structural Proof Theory, CUP 2001: the calculus
  G3ip+Gem-at (excluded middle as a rule on atoms). We know it only from
  citations (e.g. K. Irani, arXiv:2507.04449); the book was not read.
- A. S. Troelstra, H. Schwichtenberg, Basic Proof Theory, CUP 2000 (G3ip).
- We found no source for "connections between decidable literals ignore the
  prefix constraint" (relaxed connections, DESIGN-INT.md (b)).

Benchmark:
- T. Raths, J. Otten, C. Kreitz, "The ILTP Problem Library for Intuitionistic
  Logic", J. Automated Reasoning 38:261-271, 2007,
  doi:10.1007/s10817-006-9060-z (TABLEAUX 2005 version: LNAI 3702,
  pp. 333-337); http://www.iltp.de. v1.1.2: 2550 first-order problems with
  intuitionistic status (Theorem / Non-Theorem) and ratings, plus
  propositional problems.

Conclusion: the non-clausal prefixed search of nanoCoP-i, an untrusted
conversion to a sequent proof (Schmitt-Kreitz), a reflective G3ip checker in
the style of rtauto for propositional logic, Elpi-built proof terms in first
order (JProver, fpc-elpi), and decidable atoms through a type class (itauto).
See DESIGN-INT.md.

### Used in level 1-int (22 December 2026)

- Checked calculus, multiple-conclusion LJ (`MesonLJ.v`): S. Schmitt,
  C. Kreitz, "Deleting Redundancy in Proof Reconstruction", TABLEAUX 1998,
  LNAI 1397, pp. 262-276,
  https://www.cs.cornell.edu/info/people/kreitz/PDF/98tableaux-transform-redundancy.pdf
  (text read, section 2.2): "We focus on conversion into multiple conclusion
  sequent calculi (cf. [Fitting 1983])"; even there the reduction ordering
  "is not complete wrt. rule non-permutabilities" and needs wait-labels
  (their [17], Schmitt-Kreitz TABLEAUX 1995 for single-conclusion LJ). The
  Information and Computation 2000 paper could not be fetched (site not
  answering). M. C. Fitting, Proof Methods for Modal and Intuitionistic
  Logic, Reidel 1983 (cited, not read); Troelstra & Schwichtenberg (above),
  the multiple-conclusion G3im (Dragalin), not read here.
- Temporary search: Dyckhoff 1992 (above), G4ip, with the invertible rules
  applied first.
- `tauto` and `intuition` become classical as soon as `Classical_Prop` is
  loaded (measured: they prove the ILTP non-theorem LCL181+1, Pelletier 4,
  when it is); the ILTP bench and `imeson` therefore never load it.
- Benchmark: ILTP v1.1.2 propositional, 274 problems,
  https://www.iltp.de/download/ILTP-v1.1.2-propositional.tar.gz (fetched).

## Constructive completeness of IPC for finite Kripke models (22 December 2026)

Searched for phase B2 of SOUNDNESS-PLAN.md: a formal proof that every
propositional formula has an intuitionistic proof or a finite Kripke
countermodel, constructive (no axiom). Read = the paper or the repository
was opened; search = seen only in search results.

- C. Hagemeier, D. Kirst, "Constructive and Mechanised Meta-Theory of IEL
  and Similar Modal Logics" (read), https://www.ps.uni-saarland.de/extras/iel-ext/,
  code https://github.com/uds-psl/intuitionistic-epistemic-logic (branch
  extension). **Closest match.** Constructive completeness and finite model
  property for IEL (IPC plus a knowledge modality), and for K, D, T: a
  decision procedure for a cut-free sequent calculus (terminating proof
  search) gives a finite canonical model over saturated subsets of a
  subformula universe. Coq 8.13.2, about 4 min to build; their Fig. 5:
  completeness 75 spec + 325 proof lines, cut-elimination + decidability
  193 + 399, natural deduction + Lindenbaum 183 + 418, models 43 + 23. Files
  `decidability.v`, `constructiveCompleteness.v`, `embeddingIPC.v`, ...
  **No licence file** (GitHub reports none): reuse needs the authors'
  permission; usable as a reference for a rewrite. Not ssreflect; own
  formula type.
- H. Férée, S. van Gool, "Formalizing and computing propositional
  quantifiers" (CPP 2023), code https://github.com/hferee/UIML (repository
  read, paper not read): G4ip / G4iSL sequent calculi, termination,
  decision procedure for iSL (`theories/iSL/DecisionProcedure.v`), Pitts'
  uniform interpolants. **No Kripke semantics, no countermodels.** CeCILL
  2.1, Coq 8.20.1 (states it may not build elsewhere), depends on stdpp.
- I. Shillito, I. van der Giessen, R. Goré, R. Iemhoff, arXiv:2309.00486
  (abstract read): new calculus for intuitionistic strong Löb logic,
  termination and cut-admissibility in Coq. No countermodels or
  completeness; not IPC.
- H.-H. Dang, Saarland research immersion lab report, 2015 (read),
  https://www.ps.uni-saarland.de/~dang/ri-lab/report.pdf: Coq, IPC
  decidability by terminating Gentzen proof search and by Fitting
  tableaux, Heyting-algebra completeness; for Kripke models **soundness
  only**; countermodels only discussed. Code location not given in the
  report.
- Saarland "Heyting algebras and Kripke models" (read),
  https://ps.uni-saarland.de/HeytingKripke/description.html: implication
  and ⊥ only, soundness, Kripke to Heyting conversion; no completeness.
- L. Nõojärv (supervisor T. Uustalu), Theory Days 2026 slides (search
  summary only), https://theorydays.cs.ut.ee/uploads/2026/liisi-noojarv.pdf:
  Lean, terminating proof search for IPC (Corsi–Tassi multi-succedent
  calculus) returning a derivation or a Kripke countermodel, verified.
  Code not found. Lean, so a port, not a reuse.
- Lean, Kripke completeness of IPC (search only): Guo, Chen, Bentzen,
  arXiv:2310.01916 (Henkin style); Trufas, arXiv:2410.23765 (strong
  completeness, canonical model). Canonical models of infinite theories:
  classical, not what B2 needs.
- Not found: a Rocq/Coq development with G4ip and Pinto–Dyckhoff
  countermodels.
