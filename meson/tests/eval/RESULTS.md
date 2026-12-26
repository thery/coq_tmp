# Results on the evaluation set

Measured on branch prep-eval at 8ed0c822; the prover code (everything
outside tests/eval) is that of e8661a1f, built from `git archive
e8661a1f`.  `sh tests/eval/run.sh TACTIC 20000 WORKDIR`, one run each,
26 December 2026, one process per lemma, pinned on CPU 4 (E-core),
nice 19, `ulimit -v 4000000`, machine load 7 to 9 (other agents).  The
step budget decides; no time limit.  CPU: user + system seconds of the
whole `rocq compile` (about 1.5 s is the loading of mathcomp and Meson).

| tactic | proved | failed (no proof within 20000 steps) | error |
|---|---|---|---|
| nano | 16 | 13 | 19 |
| nanoi | 8 | 17 | 23 |
| nanoi_kripke | 8 | 21 | 19 |

Out of 48.  Per file, proved (nano / nanoi / nanoi_kripke): path.v 0/0/0
of 9, div.v 13/5/5 of 13, fintype.v 1/1/1 of 13, bigop.v 2/2/2 of 13.

## Errors, by cause

- A fact still polymorphic, refused ("the fact F quantifies over T"),
  5 lemmas, all three tactics: rot_cycle, rotr_cycle, mem2_seq1,
  next_rotr, prev_rotr.  The facts (cat_take_drop, rot_cycle, inE,
  next_rot, prev_rot) have an explicit argument before their type
  parameter (a section variable such as `n0`), so the rule gives them
  without instance, and the monomorphisation (prep/mono) does not
  instantiate them.
- A term that is not first order, 4 lemmas, all three tactics:
  gtn_sorted_uniq_geq (`fun z => e^~ z`), card2, cardC1, max_card
  (`[in A]`).
- "no instance found for the parameter" (prep/mono), 4 lemmas, all
  three: cardE, subsetE (the fact `unlock` at the type of a locked
  definition), add0m, addm0 (parameter `idm`).
- card0: nano fails with no message; nanoi and nanoi_kripke: "no element
  of {pred T} in the context".
- Internal errors of the type encoding (prep/types.elpi):
  nano `ts-rtable-s` on mul1m, mulm1, mul0m, mulm0, mulmDl (5);
  nanoi `ts-xrs 2 3 []` on the same 5 and addmA, addmC, addmCA, addmAC
  (9); nanoi_kripke `ts-xrs 2 1 []` on the same 5 (on addmA .. addmAC it
  fails within the budget instead).  All are statements over a monoid
  law (`Monoid.Law.type idm`, `Monoid.MulLaw.type idm`,
  `Monoid.AddLaw.type idm mul`) coerced to a function.

## Steps and time for the lemmas proved

Steps (as the budget counts them) are reported for the 16 + 8 + 8
lemmas proved, all through the reading in the sorts (ts-report).
nano: 2 to 833 steps (median 85), 1.7 to 2.4 s CPU.  nanoi and
nanoi_kripke prove the same 8 lemmas (ltn_pmod, modnDm, modnMm,
dvdn_gcdl, gcdn_modl, cardT, mulmA, mulmC) with the same steps, 14 to
18734; nanoi takes 27.8 to 192 s CPU each (the rebuilt proof term),
nanoi_kripke 2.0 to 2.6 s.

The full tables are below.

## Hand fixes of the set

Two statements did not typecheck as printed (before any run, `tc.sh`):
enum0 and card0, where `pred0` lost its type argument; fixed in
`fixes.sed` as `@pred0 (Finite.sort T)`.  No change after the run.

## Tables

### nano

```
rot_cycle              error        -    1.54  nano: the fact cat_take_drop quantifies over T : Type 
rotr_cycle             error        -    1.54  nano: the fact rot_cycle quantifies over T : Type 
mem2_seq1              error        -    1.59  nano: the fact inE quantifies over T : eqType 
size_merge             failed       -    6.86  
size_sort              failed       -    6.68  
gtn_sorted_uniq_geq    error        -    1.61  Error: nano: not a first-order term: fun z : nat => e^~ z
iota_ltn_sorted        failed       -    3.95  
next_rotr              error        -    1.60  nano: the fact next_rot quantifies over T : eqType 
prev_rotr              error        -    1.61  nano: the fact prev_rot quantifies over T : eqType 
ltn_pmod               proved      16    1.92  
divnAC                 proved      64    1.84  
modnDr                 proved     175    1.70  
modnMr                 proved      28    1.71  
modnDmr                proved     298    1.86  
modnDm                 proved     167    1.82  
eqn_modDr              proved     833    2.38  
modnMmr                proved     298    1.84  
modnMm                 proved     167    1.81  
dvdn_gcdl              proved      11    2.03  
gcdnDr                 proved     177    1.71  
gcdnMr                 proved      98    1.70  
gcdn_modl              proved      71    1.71  
enumT                  failed       -    3.87  
enum0                  failed       -    3.80  
cardE                  error        -    1.56  nano: no instance found for the parameter x : 
card0                  error        -    1.59  Error: The elpi tactic/command nano failed without giving a specific error
cardT                  proved       2    2.11  
card1                  failed       -    4.01  
cardUI                 failed       -    4.37  
cardC                  failed       -    4.14  
card2                  error        -    1.65  Error: nano: not a first-order term: [in A]
cardC1                 error        -    1.63  Error: nano: not a first-order term: [in A]
max_card               error        -    1.60  Error: nano: not a first-order term: [in A]
subsetE                error        -    1.62  nano: no instance found for the parameter x : 
subset_all             failed       -    6.42  
mulmA                  proved       5    1.81  
mulmC                  proved       4    1.76  
mul1m                  error        -    1.51  nano: internal error (ts-rtable-s): ts-rtable-s
mulm1                  error        -    1.50  nano: internal error (ts-rtable-s): ts-rtable-s
mul0m                  error        -    1.51  nano: internal error (ts-rtable-s): ts-rtable-s
mulm0                  error        -    1.47  nano: internal error (ts-rtable-s): ts-rtable-s
addmA                  failed       -    3.74  
addmC                  failed       -    3.75  
addmCA                 failed       -    3.83  
addmAC                 failed       -    3.76  
add0m                  error        -    1.58  nano: no instance found for the parameter idm : T of the fact 
addm0                  error        -    1.55  nano: no instance found for the parameter idm : T of the fact 
mulmDl                 error        -    1.62  nano: internal error (ts-rtable-s): ts-rtable-s
nano budget 20000: 16 proved, 13 failed, 19 errors
```

### nanoi

```
rot_cycle              error        -    1.61  nanoi: the fact cat_take_drop quantifies over T : Type 
rotr_cycle             error        -    1.63  nanoi: the fact rot_cycle quantifies over T : Type 
mem2_seq1              error        -    1.62  nanoi: the fact inE quantifies over T : eqType 
size_merge             failed       -    2.78  
size_sort              failed       -    2.61  
gtn_sorted_uniq_geq    error        -    1.58  Error: nanoi: not a first-order term: fun z : nat => e^~ z
iota_ltn_sorted        failed       -    2.71  
next_rotr              error        -    1.47  nanoi: the fact next_rot quantifies over T : eqType 
prev_rotr              error        -    1.46  nanoi: the fact prev_rot quantifies over T : eqType 
ltn_pmod               proved    1205  181.49  
divnAC                 failed       -    2.33  
modnDr                 failed       -    2.15  
modnMr                 failed       -    2.14  
modnDmr                failed       -    2.58  
modnDm                 proved   18625  190.17  
eqn_modDr              failed       -    2.97  
modnMmr                failed       -    2.65  
modnMm                 proved   18625  192.02  
dvdn_gcdl              proved    4615  169.65  
gcdnDr                 failed       -    2.23  
gcdnMr                 failed       -    2.21  
gcdn_modl              proved   18734   56.17  
enumT                  failed       -    2.37  
enum0                  failed       -    2.46  
cardE                  error        -    1.66  nanoi: no instance found for the parameter x : 
card0                  error        -    1.63  Error: nanoi: no element of {pred T} in the context
cardT                  proved      14   27.82  
card1                  failed       -    3.37  
cardUI                 failed       -    3.83  
cardC                  failed       -    3.33  
card2                  error        -    1.69  Error: nanoi: not a first-order term: [in A]
cardC1                 error        -    1.69  Error: nanoi: not a first-order term: [in A]
max_card               error        -    1.67  Error: nanoi: not a first-order term: [in A]
subsetE                error        -    1.62  nanoi: no instance found for the parameter x : 
subset_all             failed       -    2.53  
mulmA                  proved    1308   41.83  
mulmC                  proved     321   34.37  
mul1m                  error        -    1.73  nanoi: internal error (ts-xrs, ts-tables): ts-xrs 2 3 [] 
mulm1                  error        -    1.72  nanoi: internal error (ts-xrs, ts-tables): ts-xrs 2 3 [] 
mul0m                  error        -    1.75  nanoi: internal error (ts-xrs, ts-tables): ts-xrs 2 3 [] 
mulm0                  error        -    1.75  nanoi: internal error (ts-xrs, ts-tables): ts-xrs 2 3 [] 
addmA                  error        -    1.75  nanoi: internal error (ts-xrs, ts-tables): ts-xrs 2 3 [] 
addmC                  error        -    1.71  nanoi: internal error (ts-xrs, ts-tables): ts-xrs 2 3 [] 
addmCA                 error        -    1.72  nanoi: internal error (ts-xrs, ts-tables): ts-xrs 2 3 [] 
addmAC                 error        -    1.72  nanoi: internal error (ts-xrs, ts-tables): ts-xrs 2 3 [] 
add0m                  error        -    1.70  nanoi: no instance found for the parameter idm : T of the fact 
addm0                  error        -    1.69  nanoi: no instance found for the parameter idm : T of the fact 
mulmDl                 error        -    1.75  nanoi: internal error (ts-xrs, ts-tables): ts-xrs 2 3 [] 
nanoi budget 20000: 8 proved, 17 failed, 23 errors
```

### nanoi_kripke

```
rot_cycle              error        -    1.66  nanoi_kripke: the fact cat_take_drop quantifies over T : Type 
rotr_cycle             error        -    1.67  nanoi_kripke: the fact rot_cycle quantifies over T : Type 
mem2_seq1              error        -    1.67  nanoi_kripke: the fact inE quantifies over T : eqType 
size_merge             failed       -    2.69  
size_sort              failed       -    2.60  
gtn_sorted_uniq_geq    error        -    1.68  Error: nanoi: not a first-order term: fun z : nat => e^~ z
iota_ltn_sorted        failed       -    2.62  
next_rotr              error        -    1.68  nanoi_kripke: the fact next_rot quantifies over T : eqType 
prev_rotr              error        -    1.69  nanoi_kripke: the fact prev_rot quantifies over T : eqType 
ltn_pmod               proved    1205    2.07  
divnAC                 failed       -    2.27  
modnDr                 failed       -    2.16  
modnMr                 failed       -    2.10  
modnDmr                failed       -    2.55  
modnDm                 proved   18625    2.44  
eqn_modDr              failed       -    2.64  
modnMmr                failed       -    2.62  
modnMm                 proved   18625    2.58  
dvdn_gcdl              proved    4615    2.34  
gcdnDr                 failed       -    2.18  
gcdnMr                 failed       -    2.12  
gcdn_modl              proved   18734    2.37  
enumT                  failed       -    2.40  
enum0                  failed       -    2.46  
cardE                  error        -    1.69  nanoi_kripke: no instance found for the parameter x : 
card0                  error        -    1.61  Error: nanoi: no element of {pred T} in the context
cardT                  proved      14    2.29  
card1                  failed       -    2.74  
cardUI                 failed       -    2.86  
cardC                  failed       -    2.81  
card2                  error        -    1.72  Error: nanoi: not a first-order term: [in A]
cardC1                 error        -    1.73  Error: nanoi: not a first-order term: [in A]
max_card               error        -    1.73  Error: nanoi: not a first-order term: [in A]
subsetE                error        -    1.70  nanoi_kripke: no instance found for the parameter x : 
subset_all             failed       -    2.50  
mulmA                  proved    1308    2.16  
mulmC                  proved     321    2.02  
mul1m                  error        -    1.69  nanoi_kripke: internal error (ts-xrs, kr-cert, ts-tables): ts-xrs 2 1 [] 
mulm1                  error        -    1.72  nanoi_kripke: internal error (ts-xrs, kr-cert, ts-tables): ts-xrs 2 1 [] 
mul0m                  error        -    1.72  nanoi_kripke: internal error (ts-xrs, kr-cert, ts-tables): ts-xrs 2 1 [] 
mulm0                  error        -    1.73  nanoi_kripke: internal error (ts-xrs, kr-cert, ts-tables): ts-xrs 2 1 [] 
addmA                  failed       -    3.29  
addmC                  failed       -    3.04  
addmCA                 failed       -    3.24  
addmAC                 failed       -    3.22  
add0m                  error        -    1.67  nanoi_kripke: no instance found for the parameter idm : T of the fact 
addm0                  error        -    1.65  nanoi_kripke: no instance found for the parameter idm : T of the fact 
mulmDl                 error        -    1.74  nanoi_kripke: internal error (ts-xrs, kr-cert, ts-tables): ts-xrs 2 1 [] 
nanoi_kripke budget 20000: 8 proved, 21 failed, 19 errors
```
