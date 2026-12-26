# fixes.sed: the hand fixes of statements that do not typecheck as
# printed (README.md, RESULTS.md); applied by gen.sh after generation.
# fintype.enum0, fintype.card0: the printed statement lost the type of
# pred0 (implicit argument of enum_mem / card not inferable).
s/^Lemma enum0 (T : finType) : enum pred0 = \[::\]\.$/Lemma enum0 (T : finType) : enum (@pred0 (Finite.sort T)) = [::]./
s/^Lemma card0 (T : finType) : #|pred0| = 0\.$/Lemma card0 (T : finType) : #|@pred0 (Finite.sort T)| = 0./
