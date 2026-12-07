# DESC: B3 to B1: the erased `Child` is a `Copy` (a kid hop adds no group).
# EXPECT: 355 verified, 2 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/erase.rs",
    "LInstr::Child { dst, src, label } => Instr::Child { dst, src, label },",
    "LInstr::Child { dst, src, label } => Instr::Copy { dst, src },")
