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
