# DESC: an abortable body may have a task handle local (no `tskOf` in `plainL`): the unwinder would treat a handle as a value with no linear id (`cellVal_plain`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
for rel, old, new in [
    ('Weft/Safety/Stack.lean',
     '  (vecOf tys bd l).isNone && (ownOf tys bd l).isNone && !fnOf tys bd l && !tskOf tys bd l\n',
     '  (vecOf tys bd l).isNone && (ownOf tys bd l).isNone && !fnOf tys bd l\n'),
    ('Weft/Safety/Fail.lean',
     '  exact h.noLin hp.1.1.1 hp.1.1.2 hp.1.2 hp.2\n',
     '  exact h.noLin hp.1.1 hp.1.2 hp.2\n'),
    ('Weft/Safety/ClauseRet.lean',
     '    · rw [hpr.1.1.1] at hecb; cases hecb\n    · rw [(linOf_own hkcb).1] at hpr; cases hpr.1.1.2',
     '    · rw [hpr.1.1] at hecb; cases hecb\n    · rw [(linOf_own hkcb).1] at hpr; cases hpr.1.2'),
    ('Weft/Safety/ProgCheck.lean',
     'simp [plainL, vecOf, ownOf, fnOf, tskOf, h]',
     'simp [plainL, vecOf, ownOf, fnOf, h]'),
]:
    p = root / rel
    s = p.read_text()
    assert s.count(old) == 1, old
    p.write_text(s.replace(old, new))
