# DESC: `RetT` and `RetTS` do not need an entry block with no statement to have no unwind successor: a clause frame at the start of its entry block could then unwind through a pad while its continuation is fresh, and the unwinding drops the clause mark with no pad step (`DropG`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Stack.lean"
s = p.read_text()
old = "  ∀ blk, bd.blocks[bd.entry]? = some blk → blk.stmts.size = 0 → blk.term.kind.unwindSucc = none\n"
assert s.count(old) == 2
s = s.replace(old, "  ∀ blk, bd.blocks[bd.entry]? = some blk → blk.stmts.size = 0 → True\n")
p.write_text(s)
q = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
t = q.read_text()
old2 = "    · exact absurd (Array.isEmpty_iff_size_eq_zero.mpr hz) (by simp_all)\n    · exact he\n"
assert t.count(old2) == 2
t = t.replace(old2, "    · exact absurd (Array.isEmpty_iff_size_eq_zero.mpr hz) (by simp_all)\n    · trivial\n")
q.write_text(t)
