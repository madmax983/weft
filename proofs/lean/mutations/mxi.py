# DESC: a clause can call `sleep` in a program with a scope (`NoKidsE` with no `NoScopeTerm`): a timeout that fires in the sleep unwinds frames of the fresh continuation that can hold a scope mark (`late_sleepF`, stage X5).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1]) / "Weft/Safety"
for name, old, new in [
    ('Stack.lean',
     '    NoScopeTerm bd ∧ ∀ l, upvarL bd l = false\n',
     '    (NoScopeTerm bd ∨ True) ∧ ∀ l, upvarL bd l = false\n'),
    ('ProgCheck.lean',
     '  refine ⟨noScopeB_sound h2.1, fun l => ?_⟩\n',
     '  refine ⟨.inl (noScopeB_sound h2.1), fun l => ?_⟩\n'),
]:
    p = root / name
    s = p.read_text()
    assert s.count(old) == 1, old
    p.write_text(s.replace(old, new))
