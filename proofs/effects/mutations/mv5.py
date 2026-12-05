# DESC: (c) a handle body can take more linear parameters than the handle moves.
# EXPECT: 181 verified, 1 error
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/checker.rs"
sub(d, f, "            &&& moves.len() == prog.blocks[body].sig.lins.len()\n", "")
