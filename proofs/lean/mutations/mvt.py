# DESC: `LivePre` lets the entry block run `Live` of the continuation local (`l = l` for `∀ t, bd.kont ≠ some (l, t)`): `Live` gives that local a new cell, and the cell no longer holds the fresh continuation (`fresh_live_kont`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/Stack.lean"
s = p.read_text()
old = '      ∃ l, blk.stmts[j].kind = .Live l ∧ ∀ t, bd.kont ≠ some (l, t)\n\n/-- The cell of the continuation local'
assert s.count(old) == 1
s = s.replace(old, '      ∃ l, blk.stmts[j].kind = .Live l ∧ l = l\n\n/-- The cell of the continuation local')
p.write_text(s)
p = root / "Weft/Safety/SleepFresh.lean"
s = p.read_text()
old = "      rw [hblk] at hblk'; cases hblk'; exact hlive j hj⟩"
assert s.count(old) == 1
s = s.replace(old, "      rw [hblk] at hblk'; cases hblk'; exact (hlive j hj).imp fun _ h => ⟨h.1, rfl⟩⟩")
p.write_text(s)
