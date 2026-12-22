# DESC: a clause can sleep with a pad in a block that is not block 0 (`bd.entry = bd.entry` for `bd.entry = 0` in `SleepPad`): `FreshInv` does not say which continuation the cell of the continuation local holds there (`LivePre`), so the pad cannot drop the fresh continuation (`sleep_fresh_pre`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/Stack.lean"
s = p.read_text()
old = '  b = bd.entry ∧ bd.entry = 0 ∧\n    (∀ (j : Nat) (hj : j < blk.stmts.size), ∃ l, blk.stmts[j].kind = .Live l ∧'
assert s.count(old) == 1
s = s.replace(old, '  b = bd.entry ∧ bd.entry = bd.entry ∧\n    (∀ (j : Nat) (hj : j < blk.stmts.size), ∃ l, blk.stmts[j].kind = .Live l ∧')
p.write_text(s)
p = root / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '  exact ⟨h1, h2, liveOnlyB_sound h3, constArgsB_sound h4, padKB_sound h5⟩'
assert s.count(old) == 1
s = s.replace(old, '  exact ⟨h1, (fun _ => rfl) h2, liveOnlyB_sound h3, constArgsB_sound h4, padKB_sound h5⟩')
p.write_text(s)
