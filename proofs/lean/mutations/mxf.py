# DESC: a task handle can name the child of a scope of another task (`ResT` with `sc.owner = sc.owner`): a `join` of a child that failed marks the scope of the joining task as seen, and the other task must keep its scope (stage X4).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1]) / "Weft/Safety"
for name, old, new in [
    ('Inv.lean',
     'x.scope = some sid ∧ s.scopes[sid]? = some sc ∧ sc.owner = s.cur\n',
     'x.scope = some sid ∧ s.scopes[sid]? = some sc ∧ sc.owner = sc.owner\n'),
    ('Inv.lean',
     'h1, by rw [h2, hsc.2.1]; exact ho⟩',
     'h1, rfl⟩'),
    ('Spawn.lean',
     '        · unfold dropTask; split <;> exact how.1\n',
     '        · rfl\n'),
]:
    p = root / name
    s = p.read_text()
    assert s.count(old) == 1, old
    p.write_text(s.replace(old, new))
