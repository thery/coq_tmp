# Harrison's automated reasoning in Elpi

An Elpi (λProlog) version of the procedures of John Harrison's *Handbook of
Practical Logic and Automated Reasoning* (Cambridge University Press, 2009).
Harrison's OCaml code (https://www.cl.cam.ac.uk/~jrh13/atp/, © 2003–2007
John Harrison, BSD licence, see `LICENSE-Harrison.txt`) is the specification;
the Elpi files use Elpi's own means (binders, unification variables, `==>`,
search, constraints) rather than following the OCaml line by line.

The full description, procedure by procedure, with the Elpi features used,
tests and timings, is in `doc/harrison-elpi.typ`
(`typst compile doc/harrison-elpi.typ`).

Formulas are written as strings in Harrison's ASCII syntax, so in Elpi, as in
OCaml without his quotations, the backslashes of the connectives are doubled:
`parse "p /\\ q ==> q \\/ r"`. The parser also reads `∧ ∨ ¬ ⇒ ⇔ ∀ ∃ ⊤ ⊥`, which
need no escapes: `parse "p ∧ q ⇒ q ∨ r"`.

Each `.elpi` file accumulates the files it depends on (`accumulate lib.`,
from `tests/` `accumulate "../prop".`), so every file runs or opens on its
own, without `-I` or a list of files: `elpi -test tests/skolem-examples.elpi`,
`elpi -exec bench tools/bench.elpi -- meson p38 1`; the language server can
open any of them. The files must keep their relative places (library at the
top, `tests/`, `tools/`). See `ELPI4.md`, section 4.

- `*.elpi`: one file per OCaml file of the book (`intro` (chapter 1: the toy expression simplifier, parser and printer), `formulas`, `prop`, `propexamples`, `defcnf`, `dp`, `stal`, `bdd`, `fol`, `skolem`, `herbrand`, `unif`, `tableaux`, `resolution`, `prolog`, `meson`, `skolems`, `equal`, `cong`, `rewrite`, `order`, `completion`, `eqelim`, `paramodulation`, `decidable`, `qelim`, `num`, `cooper`, `complex`, `real`, `grobner`, `geom`, `interpolation`, `combining`, `lcf`, `lcfprop`, `folderived`, `lcffol`, `tactics`, `limitations`), `lib.elpi` for finite sets.
  Chapter 5 (decidable problems): `decidable.elpi` (AE fragment, miniscoping,
  syllogisms, finite models, monadic formulas), `qelim.elpi` (quantifier
  elimination, dense linear orders), `num.elpi` (exact integers and rationals:
  Elpi integers while they fit, big integers of `bignum.elpi` beyond), `cooper.elpi` (Presburger
  arithmetic), `complex.elpi` (complex quantifier elimination), `real.elpi`
  (real quantifier elimination, Cohen–Hörmander), `grobner.elpi` (Gröbner
  bases), `geom.elpi` (geometry theorem proving, Wu's method),
  `interpolation.elpi` (Craig interpolation), `combining.elpi`
  (Nelson–Oppen combination of decision procedures).
  Chapter 6 (interactive theorem proving): `lcf.elpi` (an LCF kernel: the
  theorem constructor is a fresh constant made by `pi`, see its header for
  what is guaranteed), `lcfprop.elpi` (propositional derived rules, a
  tableau prover producing proofs), `folderived.elpi` (first-order derived
  rules: equality, quantifiers, substitution), `lcffol.elpi` (a
  first-order tableau prover producing proofs), `tactics.elpi` (goals,
  tactics and Mizar-style declarative proofs). Chapter 7:
  `limitations.elpi` (Gödel numbering, Delta and Sigma_1 sentences, Turing
  machines, Robinson arithmetic with LCF proofs, Gödel's theorems).
- `tests/*-examples.elpi`: the book's examples, checked against the results of the OCaml code; each one prints what it runs and what it gets (helpers in `tests/check.elpi`); run one with `elpi -test tests/prop-examples.elpi`, all with `./test.sh` (full output in `tests/logs/`).
- `tools/`: building Harrison's OCaml code from a preprocessed copy
  (`build-ocaml.sh`, `unquote.ml`), the OCaml reference drivers (`ocaml/`,
  run with `ocaml-run.sh NAME`; `ocaml-intro.sh` and `ocaml-lim.sh` for `intro.ml` and `limitations.ml`), line counts (`count.sh`) and timings of
  Elpi against the compiled OCaml (`bench.sh`, with `bench.elpi`,
  `bench-sort.sh` for the permutation sort of `prolog.ml` (with `plain-sort.elpi`, the sort as plain Elpi clauses), `bench-ch5.elpi` for chapter 5 on `tests/qe-problems.elpi`, extra problems in `bench-problems.elpi`, and
  `ocaml/bench.ml`), and micro-benchmarks of Elpi operations (`costs.elpi`), and counts of
  the steps of Harrison's resolution (`ocaml/rescount.ml`).
  `num-sizes.sh` measures the sizes of the numbers met by Harrison's chapter 5
  code on the book's examples (with `ocaml/numwatch.ml` and `ocaml/numsize.ml`).
  The OCaml sources are downloaded into `ocaml-src/` (not versioned).

## Elpi syntax

The code is written in Elpi 4 syntax (the rules, with quotes of the Elpi
manual, are in `ELPI4.md`):

- signatures without modes: `pred p A, B -> C.` (inputs before `->`,
  outputs after; `pred p -> A.` when all are outputs), `func` for the
  deterministic ones; `(pred)` for the type of a goal or a rule;
- types and constructors with `data` and `symb`: `data form.`,
  `symb (&&) : form -> form -> form.`;
- local hypotheses with `==>` (`H ==> G`, several as a list `[H1, H2] ==> G`),
  and `=!=>` where the hypothesis ends with a cut: `copy (fvar N) X =!=> copy F G`.
- no anonymous predicates as arguments of `std.map`, `std.forall`,
  `std.fold`, `solutions`, ...: each is a named predicate with a signature,
  e.g. `std.forall Eqs unify-pair` with `unify-pair (pr S T) :- S = T.`
  Lambdas remain for binders (`pi x\`, the bodies of `all` and `ex`, terms
  with a hole) and for the continuations given to `askolemize`, `skolemize`
  and the definitional CNF, whose argument only exists under the binders
  those open.

One predicate, `herbloop.next` (herbrand.elpi), keeps the old `i:` / `o:`
markers: it has an output before its last input, which `->` cannot express.

Requires Elpi 4.1.1 (`opam env --root=/home/thery/opam-rocq.9.1.0 --switch=alectryon`).
The elements of sets are ordered by `compare` (lib.elpi), the order of
OCaml's compare on Harrison's types, so that results do not depend on Elpi's
internal order of constants (which changed between Elpi 3.7.1 and 4.1.1).
`doc/harrison-elpi.typ` still describes the Elpi 3.7.1 version (syntax of
its code excerpts, and timings).
