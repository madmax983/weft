# DESC: `itemCount` rounds down (`(hi - lo) / size`): the last chunk of a `par_chunks` with fewer than `size` elements gets no task (stage F3, `itemRange_cover`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Sem/Fan.lean"
s = p.read_text()
old = "def itemCount (lo hi size : Nat) : Nat := (hi - lo + size - 1) / size\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "def itemCount (lo hi size : Nat) : Nat := (hi - lo) / size\n"))
