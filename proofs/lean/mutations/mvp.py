# DESC: the first step of the unwinding of a sleeping fresh clause can start while children of its scopes are live (`True` for `NoPend` in `KidsQ`, P6): the step does not wait for the children, so `unwTF0_noPendF` and `FreshW.unwN` fail.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/LateFresh.lean"
s = p.read_text()
old = "  pre = false → (∀ w ∈ r.frames ++ W1, NoScopeW w) ∨ NoPend s (X ++ .clause k :: W1)\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "  pre = false → (∀ w ∈ r.frames ++ W1, NoScopeW w) ∨ True\n"))
