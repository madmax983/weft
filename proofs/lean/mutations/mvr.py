# DESC: a clause can sleep with a pad after it moves a local into the argument (`o = o` for `∃ c, o = .Const c` in `SleepPad`): the read of the argument can change the cell of the continuation local (`sleep_fresh_pre`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/Stack.lean"
s = p.read_text()
old = '    (∀ o ∈ args.toList, ∃ c, o = .Const c) ∧\n    ∃ (p : BlockId) (pblk : Block)'
assert s.count(old) == 1
s = s.replace(old, '    (∀ o ∈ args.toList, o = o) ∧\n    ∃ (p : BlockId) (pblk : Block)')
p.write_text(s)
p = root / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '  exact ⟨h1, h2, liveOnlyB_sound h3, constArgsB_sound h4, padKB_sound h5⟩'
assert s.count(old) == 1
s = s.replace(old, '  exact ⟨h1, h2, liveOnlyB_sound h3, fun _ _ => rfl, padKB_sound h5⟩')
p.write_text(s)
