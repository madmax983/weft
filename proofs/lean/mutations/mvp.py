# DESC: a clause can call `sleep` in a program that spawns (`True` for `NoSpawnE env` in `NoKidsE`, `true` in `noKidsEB`): another task can run while the continuation is fresh, and the scheduler keeps a sleeper with a fresh continuation only when it is the one task (`OneTask`, `FreshSl`). The first proof that fails is `NoKidsE.noScopes`.
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1]) / "Weft/Safety"
for name, old, new in [
    ('Stack.lean',
     '  NoSpawnE env ∧ ∀ (b : BodyId) (bd : Body), env.prog.bodies[b]? = some bd →\n    NoScopeTerm bd ∧',
     '  True ∧ ∀ (b : BodyId) (bd : Body), env.prog.bodies[b]? = some bd →\n    NoScopeTerm bd ∧'),
    ('ProgCheck.lean',
     'noSpawnEB env && env.prog.bodies.all fun bd =>',
     'true && env.prog.bodies.all fun bd =>'),
    ('ProgCheck.lean',
     '  refine ⟨noSpawnEB_sound h.1, fun b bd hb => ?_⟩\n',
     '  refine ⟨trivial, fun b bd hb => ?_⟩\n'),
]:
    p = root / name
    s = p.read_text()
    assert s.count(old) == 1, old
    p.write_text(s.replace(old, new))
