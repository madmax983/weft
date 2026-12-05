# DESC: (c) `Call` can move one slot twice.
# EXPECT: 181 verified, 1 error
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/checker.rs"
sub(d, f, "            &&& moves.len() == prog.blocks[block].sig.lins.len()\n            &&& moves.no_duplicates()\n", "            &&& moves.len() == prog.blocks[block].sig.lins.len()\n")
