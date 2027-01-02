# DESC: a clause frame that runs its pad on an interrupt of a sleep can have lent cells that are cells of the frames of the fresh record (`r.frames ++ Y` for `Y` in `PadG`, D5): the pad step moves the frame below those frames, so its lent cells are no longer cells of lower frames (`unwTF_stepP`, `framesU_padMove`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/LateFresh.lean"
s = p.read_text()
old = "r.frames ≠ [] ∧ LentBelow G Y\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "r.frames ≠ [] ∧ LentBelow G (r.frames ++ Y)\n"))
