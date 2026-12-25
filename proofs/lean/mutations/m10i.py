# DESC: a program with a scope and no `spawn` needs no rule for its handlers of `Fail` (`NoScopes` without `NoScopeTerm`): the frames of a fresh continuation in an unwinding could hold a scope mark (`chain_noScope`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1]) / "Weft/Safety"
for name, old, new in [
    ('Stack.lean',
     'env.prog.bodies[b]? = some bd → NoScopeTerm bd ∧ NoSpawnTerm bd\n',
     'env.prog.bodies[b]? = some bd → True ∧ NoSpawnTerm bd\n'),
    ('Stack.lean',
     'fun b bd _ hb => ⟨(h.2 b bd hb).1, h.1 b bd hb⟩',
     'fun b bd _ hb => ⟨trivial, h.1 b bd hb⟩'),
    ('ProgCheck.lean',
     'exact ⟨noScopeB_sound this.1, noSpawnB_sound this.2⟩',
     'exact ⟨trivial, noSpawnB_sound this.2⟩'),
]:
    p = root / name
    s = p.read_text()
    assert s.count(old) == 1, old
    p.write_text(s.replace(old, new))
