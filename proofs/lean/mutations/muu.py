# DESC: the check of a light body does not look at upvar locals (`lightBodyB`): a frame of an unwinding can hold a lent cell, and the unwinding frame does not own the cells inside it (`pairwise_unwind`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Unwind.lean"
s = p.read_text()
old = "  bd.blocks.all (lightBlockB bd) && (List.range bd.locals.size).all fun l => !upvarL bd l\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "  bd.blocks.all (lightBlockB bd) && (List.range bd.locals.size).all fun l => true\n"))
