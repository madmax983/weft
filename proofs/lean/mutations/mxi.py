# DESC: the first step of the unwinding of a sleeping fresh clause looks only at the frames below the clause mark for scope marks (`W1` for `r.frames ++ W1` in `KidsQ`, P6): a scope mark in the frames of the fresh record can have live children, so `unwTF0_noPend` fails.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/LateFresh.lean"
s = p.read_text()
old = "  pre = false → (∀ w ∈ r.frames ++ W1, NoScopeW w) ∨ NoPend s (X ++ .clause k :: W1)\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "  pre = false → (∀ w ∈ W1, NoScopeW w) ∨ NoPend s (X ++ .clause k :: W1)\n"))
