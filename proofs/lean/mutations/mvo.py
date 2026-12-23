# DESC: a clause can call `sleep` on a back edge (`nn = nn` for `b < nn` in `SleepPre`): the wake can end the quantum while the continuation is fresh, and the scheduler has no case for that (`sleep_fresh_pre`, `sleep_wakeF`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/Stack.lean"
s = p.read_text()
old = '    b < nn ∧ P nn ∧ NoSpawnE env'
assert s.count(old) == 1
s = s.replace(old, '    nn = nn ∧ P nn ∧ NoSpawnE env')
p.write_text(s)
p = root / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '      sleepB_sound h.2 hd h.1, hlt, hP, noSpawnEB_sound hns⟩'
assert s.count(old) == 1
s = s.replace(old, '      sleepB_sound h.2 hd h.1, (fun _ => rfl) hlt, hP, noSpawnEB_sound hns⟩')
p.write_text(s)
