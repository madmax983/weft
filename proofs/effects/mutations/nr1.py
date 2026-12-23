# DESC: near rule: `handle` of a near body without the check that its clauses resume first.
# EXPECT: 260 verified, 2 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/checker.rs"
sub(d, f, "            &&& prog.blocks[body].sig.near ==> near_clauses(prog, clauses)\n", "")
