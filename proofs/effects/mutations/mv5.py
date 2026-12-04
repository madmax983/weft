# DESC: (c) a handle body can take linear parameters.
# EXPECT: 143 verified, 1 error
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/checker.rs"
sub(d, f, "            &&& prog.blocks[body].sig.lins.len() == 0\n", "")
