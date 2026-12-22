# DESC: a clause can call `sleep` in a program that spawns (`True` for `NoSpawnE env` in `SleepPre`, `true` in `sleepPreB`): another task can run while the continuation is fresh, and the scheduler keeps a sleeper with a fresh continuation only when it is the one task (`OneTask`, `FreshSl`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/Stack.lean"
s = p.read_text()
old = "    b < nn ∧ P nn ∧ (∀ l, unwL tys bd l = true) ∧ NoSpawnE env"
assert s.count(old) == 1
p.write_text(s.replace(old, "    b < nn ∧ P nn ∧ (∀ l, unwL tys bd l = true) ∧ True"))
p = root / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "    blk.term.kind.unwindSucc.isNone && allUnwLB tys cb && noSpawnEB env &&"
assert s.count(old) == 1
s = s.replace(old, "    blk.term.kind.unwindSucc.isNone && allUnwLB tys cb && true &&")
old = "      sleepB_sound h.2 hd h.1, hlt, hP, allUnwLB_sound hl, noSpawnEB_sound hns⟩"
assert s.count(old) == 1
p.write_text(s.replace(old, "      sleepB_sound h.2 hd h.1, hlt, hP, allUnwLB_sound hl, trivial⟩"))
