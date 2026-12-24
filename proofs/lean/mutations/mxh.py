# DESC: a program with a scope has no rule for the clauses of `Fail` (`FailH` with `True` for `RetT`): a clause that takes the `fail` of a failed child could suspend with a fresh continuation (stage X4).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1]) / "Weft/Safety"
for name, old, new in [
    ('Stack.lean',
     '(∀ l, upOf cbb l = none) ∧\n        RetT env cbb ∧ plainL tys cbb cbb.ret = true\n\n/-- The rule',
     '(∀ l, upOf cbb l = none) ∧\n        True ∧ plainL tys cbb cbb.ret = true\n\n/-- The rule'),
    ('ProgCheck.lean',
     'retTB_sound h.1.2, h.2⟩',
     'trivial, h.2⟩'),
    ('ProgCheck.lean',
     '      RetT env cbb ∧ plainL',
     '      True ∧ plainL'),
]:
    p = root / name
    s = p.read_text()
    assert s.count(old) == 1, old
    p.write_text(s.replace(old, new))
