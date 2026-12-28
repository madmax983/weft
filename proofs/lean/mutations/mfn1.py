# DESC: an item of a chain takes one element of the next item (`itemRange` ends at `+ size + 1`): two tasks could get the same element (stage F3, `itemRange_disjoint`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Sem/Fan.lean"
s = p.read_text()
old = "  (lo + i * size, min (lo + i * size + size) hi)\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "  (lo + i * size, min (lo + i * size + size + 1) hi)\n"))
