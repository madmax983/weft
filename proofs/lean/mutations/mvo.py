# DESC: a clause can call `sleep` on a back edge (`nn = nn` for `b < nn` in `SleepPre`): the wake can end the quantum while the continuation is fresh, and the scheduler has no case for that (`sleep_fresh_pre`, `sleep_wakeF`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1]) / "Weft/Safety"
for name, old, new in [
    ('Stack.lean',
     '    b < nn ∧ P nn ∧ NoKidsE env',
     '    nn = nn ∧ P nn ∧ NoKidsE env'),
    ('ProgCheck.lean',
     'hd h.1, hlt, hP, noKidsEB_sound hns⟩',
     'hd h.1, (fun _ => rfl) hlt, hP, noKidsEB_sound hns⟩'),
]:
    p = root / name
    s = p.read_text()
    assert s.count(old) == 1, old
    p.write_text(s.replace(old, new))
