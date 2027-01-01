# DESC: `LentBelow G Y` lets a lent cell of `G` be a cell of `G` itself (`.code G :: Y` for `Y`, D5): the pad step can move `G` below a frame that owns the cell, and the frames are not disjoint (`framesU_padMove`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/LateFresh.lean"
s = p.read_text()
old = "  ∀ l ∈ G.lent, ∃ a, G.cells[l]? = some (some a) ∧ ∃ w ∈ Y, ∃ l', w.cellOf l' = some a\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "  ∀ l ∈ G.lent, ∃ a, G.cells[l]? = some (some a) ∧ ∃ w ∈ SFrame.code G :: Y, ∃ l', w.cellOf l' = some a\n"))
