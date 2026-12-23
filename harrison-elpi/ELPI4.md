# Elpi 4 syntax: the rules used for this port

The code is written for Elpi 4.1.1. This note gives, for each piece of old
syntax we used, what Elpi 4 says about it and what we write now. Every rule
is taken from Elpi's own manual and sources, as shipped in the release
tarball `elpi-4.1.1.tbz`
(<https://github.com/LPCIC/elpi/releases/download/v4.1.1/elpi-4.1.1.tbz>,
the file opam installs). The paths below are paths in that tarball; the same
files are at `https://github.com/LPCIC/elpi/blob/v4.1.1/<path>`.

Sources read:

- `docs/base/syntax/type-declarations.rst` (signatures, `data`, `symb`,
  `typeabbrev`)
- `docs/base/compatibility.rst` (section "Superseded Elpi keywords" and
  "Older signature forms")
- `docs/base/syntax/inference-rules-and-queries.rst` (`==>`, `=!=>`, `=>`)
- `docs/base/syntax/lexical-conventions.rst` (precedence table)
- `docs/base/features/determinacy-checking.rst`, `docs/base/features/pitfalls.rst`
- `src/parser/grammar.mly` (rules `pred`, `pred_item`, `anonymous_pred`)
- `docs/base/syntax/file-structure-and-attributes.rst` (`accumulate`)
- `CHANGES.md` (v3.8.0: `data`, `symb`)

## 1. Predicate signatures: no `i:` / `o:`

The manual (type-declarations.rst, "Predicate signatures"):

> A predicate is declared with `pred` or `func`. The argument types are
> listed comma-separated, and a single `->` splits the *input* arguments
> (before it) from the *output* arguments (after it)

> Exactly one `->` is allowed; the other two shapes omit it:
>
>     func same-length  list A, list B.       % no arrow: every argument is an input
>     pred ancestor  -> person, person.       % leading arrow: every argument is an output

This holds for `pred` as well as `func`: in `grammar.mly` both keywords go
through the same rule, and a list without `->` gives every argument the mode
`Input`. The markers are old syntax (compatibility.rst, "Older signature
forms"):

> The `i:` / `o:` markers survive, but only *inline* [...]: `pred name i:int,
> o:string.` is the old spelling of `pred name int -> string.`. Unlike `->`
> they can also *interleave* inputs and outputs (`:functional pred name o:A,
> i:A.`), the one thing `->` cannot express, but that is discouraged: keep
> the outputs last.

So `pred p i:A, o:B` is still accepted (no warning in 4.1.1) but is the old
spelling. What we write:

| old                              | Elpi 4                     |
|----------------------------------|----------------------------|
| `pred p i:A, i:B, o:C.`          | `pred p A, B -> C.`        |
| `pred p i:A.`                    | `pred p A.`                |
| `pred p o:A, o:B.`               | `pred p -> A, B.`          |
| `(pred i:A, o:B)` (as a type)    | `(pred A -> B)`            |
| `(pred i:A)`                     | `(pred A)`                 |
| `(pred o:A)`                     | `(pred -> A)`              |

Interleaved modes (an output before an input) cannot be written with `->`.
We had four:

- `falsifiable o:list bool, i:prop` and
  `satisfying i:list form, o:list bool, i:prop, o:form` (prop.elpi): the
  arguments are reordered so that the outputs come last, as the manual says
  (`falsifiable (pred) -> list bool`, `satisfying list form, (pred) -> list
  bool, form`); the calls are changed to match.
  `falsifiable` gets `:index (_ 1)`, so that it is still indexed on the list.
  The same for `digit o:int, i:list int` in tools/costs.elpi, now
  `digit list int -> int`.
- `herbloop.next ... o:int, i:B` (herbrand.elpi): here the input `S` must be
  last, because `herbloop.next ... N` is passed as a continuation that
  receives `S` (a partial application, not a lambda, so that the tuples are
  not copied at each step), and the output `N` is captured in it. **This
  one keeps the old `i:` / `o:` markers**; see "Open question" below.

## 2. Types and constructors: `data` and `symb`, no `kind` / `type`

The manual (type-declarations.rst): "``data`` introduces a new type or type
constructor: a bare name for a type with no parameters, or a name followed by
one placeholder per parameter", and "``symb`` gives a constant a type".
compatibility.rst, "Superseded Elpi keywords":

> `kind name type -> … -> type` is now `data name A … Z`, one placeholder per
> parameter instead of one `type ->`

> `type name <type>` for a *data constructor* is now `symb name <type>`

`data` takes one name (`data a, b.` is a syntax error); `symb` takes a
comma-separated list of names, and the `:` before the type is optional but
"With more than one name the `:` earns its keep". We always write the `:`,
as in the Elpi developer's example `symb cons : A -> list A -> list A.`

| old                                  | Elpi 4                                  |
|--------------------------------------|-----------------------------------------|
| `kind form type.`                    | `data form.`                            |
| `kind inst type -> type.`            | `data inst A.`                          |
| `type bot, top form.`                | `symb bot, top : form.`                 |
| `type (&&) form -> form -> form.`    | `symb (&&) : form -> form -> form.`     |

Infix constructors keep their parentheses, as in the manual's
`symb (+) : int -> int -> int = "std.1".` (type-declarations.rst).

`typeabbrev` is unchanged: the manual lists it as the current form
("``typeabbrev`` for abbreviations", e.g. `typeabbrev (assoc A) (list (pair
string A)).`).

Built-in types (`int`, `string`, `float`) and the prelude's `list`,
`option`, `pair`, `bool` are not declared by us and need nothing.

The type `prop` (of goals, and of the rules we keep as data and add with
`==>`) is old syntax too (compatibility.rst): "The type `prop`, and its
λProlog spelling `o`, is now `(pred)`, with `(func)` for the deterministic
case." We write `(pred)`.

## 3. Implication: `==>` and `=!=>`, no `=>`

The manual (inference-rules-and-queries.rst):

> `H ==> g`: solve `g` with the extra rule `H` added to the program for the
> duration of `g`; `[H1, H2] ==> g` adds several [...]. `=!=>` is `==>`
> with a cut automatically appended to `H`'s body

> `=>` is the traditional λProlog spelling of the same implication as `==>`.
> The two differ only in precedence. `==>` binds looser than `,`, so
> `a, b ==> c, d` reads `a, (b ==> (c, d))`; `=>` binds tighter, so
> `a, b => c, d` reads `a, (b => c), d` [...] This manual writes `==>`
> throughout.

> `H =!=> G` adds `H` for the duration of `G` with a cut appended to its
> body: a rule `head :- body` becomes `head :- body, !`, and a bare fact
> `head` becomes `head :- !`.

and (determinacy-checking.rst) "This is what `=!=>` is *for*: a rule known
only at run time, meant to fire once, in a predicate the checker must keep
treating as deterministic."

In the precedence table (lexical-conventions.rst) `;` is below `==>` and
`=!=>`, which are below `,`, which is below `=>`. So `==>` and `=>` read the
same wherever the implication is the last goal of a conjunction, or is in
its own parentheses; it differs only when goals follow `H => G` without
parentheses.

Rules used for each of our `=>`:

- **R1.** `H => G` becomes `H ==> G` when the reading is unchanged: we
  checked that in every one of our occurrences the implication is the last
  goal of its conjunction (of the rule body, of a lambda body or of a
  parenthesised group) or is already in parentheses. No parentheses had to
  be added.
- **R2.** `(A :- !) => G`, a single hypothetical rule whose whole body is a
  cut, becomes `A =!=> G`: by the quotation above `=!=>` turns the fact `A`
  into exactly `A :- !`.
- **R3.** Where the cut is not the whole body (`(A :- !, B) => G`: the cut
  comes before other goals, while `=!=>` would put one after them), or where
  a list of rules mixes facts and rules with a cut, R1 is used and the
  explicit cuts stay as they are: `=!=>` would add cuts that the code does
  not have now (on every fact of the list, or at the end of the body).
- **R4.** Several hypothetical rules are given as a list, `[H1, H2] ==> G`, the
  form of the manual, not as a conjunction `(H1, H2) ==> G`. Both add the
  rules in the same order (H1 tried first; checked on a small program with
  `=>`, `==>` and both forms). The conjunction form does not work with
  `==>` in Elpi 4.1.1 when it contains a rule with `:-`, although it works
  with `=>`: `((a :- !), b) ==> g` is rejected ("Assemble: Declaring a rule
  for built predicate:!") and in `(f, (pi x\ r x :- b x)) ==> g` the `f` is
  taken as a goal ("DetCheck: Found relational atom"). We use the list form
  for all four conjunctions of rules, also the two with facts only.

Per occurrence (line numbers of the old files):

| file:line                     | rule |
|-------------------------------|------|
| completion.elpi 94, 112, 120, 134, 135, 149 | R1 |
| cong.elpi 39                  | R1 |
| defcnf.elpi 42                | R1 |
| dp.elpi 128, 179 (conjunction of facts) | R4 |
| dp.elpi 173, 215, 243 | R1 |
| dp.elpi 251 (`code` facts and `(opposite N N1 :- !)` rules together) | R4 (and R3) |
| fol.elpi 50, 77 (`(copy (fvar N) X :- !) => ...`) | R2 |
| formulas.elpi 189             | R1 |
| herbrand.elpi 82              | R1 |
| lib.elpi 125 (a fact and a `pi` rule) | R4 |
| meson.elpi 47, 67             | R1 |
| prop.elpi 38, 281             | R1 |
| resolution.elpi 163, 181, 193, 195, 209 (two) | R1 |
| tableaux.elpi 58, 60          | R1 |
| tests/completion-examples.elpi 52 (two), 81, 85 | R1 |
| tests/dp-examples.elpi 19, 35 | R1 |
| tests/prop-examples.elpi 37   | R1 |
| tests/rewrite-examples.elpi 24 | R1 |
| tests/skolem-examples.elpi 13 (`(pi As Bs\ copy ... :- !, std.map As copy Bs) => ...`) | R1 (R3) |
| tests/unif-examples.elpi 17 (`(copy (fvar N) X :- !) => ...`) | R2 |
| tools/bench.elpi 55; tools/costs.elpi 98, 101 | R1 |

The `==>` and `<=>` inside strings (Harrison's concrete syntax of formulas)
are not Elpi syntax and are unchanged.

## 4. Each file accumulates its dependencies

Every file `accumulate`s the files it uses, grafts on or extends (for
example skolem.elpi grafts before `"psimplify1.default"` of prop.elpi, so it
has `accumulate prop.`), and nothing else. A file is then complete on its
own: `elpi -test tests/skolem-examples.elpi` (no `-I`, no list of files),
and the language server can open any of them.

- `docs/base/syntax/file-structure-and-attributes.rst`: "A plain name is
  resolved first relative to the file that accumulates it, and then along
  every directory passed with `elpi -I PATH` (repeatable) [...] A file is
  loaded **once** even if it is accumulated from several places, so
  accumulation forms a graph, not a tree." (Also `docs/base/compatibility.rst`:
  "Elpi accumulates each file **once**, even if several accumulated files
  each accumulate it too".) In the sources: `src/utils/util.ml`
  (`std_resolver`: the directory of the accumulating file, then the `-I`
  directories) and `src/parser/parse.ml` (`parse_file_contents`: one parse
  per directory and text).

What we write: a library file names its siblings (`accumulate lib.`); a
file in `tests/` or `tools/` names them through `..`
(`accumulate "../prop".`, `accumulate "../tests/problems".`) and its own
siblings plainly (`accumulate check.`). Checked: a file reached through two
paths (`a`, `sub/../a`) is loaded once, and the test logs are the same as with
the former command lines (`elpi -I . -I tests`, test files listing every file):
same printed lines, same warnings, except the two warnings of prop.elpi in the
three test files that no longer load it (completion, rewrite, unif).
Accumulates come first in each file, and each file's dependencies come before
it, so the rules of a predicate spread over several files (`compare.rank` in
lib, formulas and completion; the grafts of skolem.elpi; `pp-unicode`) are in
the same order as before.

## Open question

`herbloop.next` (herbrand.elpi) needs an output before an input, which only
the old `i:` / `o:` markers can say (the manual calls this "discouraged" but
gives no other spelling). It keeps them for now. The other ways out are: a
lambda `(s\ herbloop.next ... s N)` in place of the partial application
(which the comment there says copies the tuples at each step), or
declaring `N` an input (the clause head has a plain variable there, so the
run would be the same, but the signature would no longer say that `N` is
computed). To be decided.

## Note: Elpi 4 orders terms differently

Not a syntax point, but found while checking the port: `cmp_term` does not
order constructors the same way in Elpi 3.7.1 and in Elpi 4.1.1 (for
example `cmp_term (atom "P" []) (neg (atom "P" []))` is `gt` in 3.7.1 and
`lt` in 4.1.1). Our sets (lib.elpi) are sorted by `cmp_term`, so the order of
literals in a disjunct changes, and with it the depth at which a tableau
closes a branch. With the old syntax unchanged, 10 `splittab` examples of
tests/tableaux-examples.elpi give other depth lists under 4.1.1 than under
3.7.1 (all 268 pass under 3.7.1; 258 under 4.1.1). The conversion itself changes nothing: under 4.1.1 the converted code prints
the same lines as the old code (all 12 test files, times left aside), with
the same warnings, and the same 10 examples fail.

Since then the sets no longer use `cmp_term`: lib.elpi has its own order,
`compare`, the order of OCaml's `compare` on Harrison's types (constructors
in the order of their declaration, given next to it by `compare.rank`;
arguments left to right). The `splittab` results now equal Harrison's on 54
of the 59 problems (51 with the old code under Elpi 3.7.1, 48 under 4.1.1),
and the order of the `meson` depths on 57 of 59 (55, 50). The other ones
differ probably because Harrison's bound variables and Skolem functions have
names compared as strings, where ours are Elpi binders (not checked).
