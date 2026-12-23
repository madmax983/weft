# DESC: a clause can call `sleep` in a program with a scope (`NoKidsE` with no `NoScopeTerm`): a timeout that fires in the sleep unwinds frames of the fresh continuation that can hold a scope mark (`late_sleepF`, stage X5).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1]) / "Weft/Safety"
for name, old, new in [
    ('Stack.lean',
     '  NoSpawnE env ∧ ∀ (b : BodyId) (bd : Body), env.prog.bodies[b]? = some bd → NoScopeTerm bd\n',
     '  NoSpawnE env ∧ ∀ (b : BodyId) (bd : Body), env.prog.bodies[b]? = some bd → NoScopeTerm bd ∨ True\n'),
    ('ProgCheck.lean',
     '  exact noScopeB_sound ((Array.all_eq_true.mp h.2) b hlt)\n',
     '  exact .inl (noScopeB_sound ((Array.all_eq_true.mp h.2) b hlt))\n'),
]:
    p = root / name
    s = p.read_text()
    assert s.count(old) == 1, old
    p.write_text(s.replace(old, new))
