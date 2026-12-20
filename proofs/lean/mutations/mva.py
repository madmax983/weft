# DESC: a write to a cell does not need a bound on a continuation value (`own_store` without `KontV`): a cell could then hold a continuation with no record, and `UnwindKont` of it would read no record (`OwnInv.kont`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Own.lean"
s = p.read_text()
old = "    (hfx : BufsFlat s bx) (hkx : KontV s x := by kont_ok) :\n"
assert s.count(old) == 1
s = s.replace(old, "    (hfx : BufsFlat s bx) (hkx : True := by trivial) :\n")
old2 = "    · exact hkx k (Option.some.inj (Option.some.inj hv))\n"
assert s.count(old2) == 1
s = s.replace(old2, "    · exact absurd hkx (by simp)\n")
p.write_text(s)
