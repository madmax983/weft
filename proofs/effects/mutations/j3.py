# DESC: (c) the join lets `lin` differ on an edge.
# EXPECT: 167 verified, 1 error
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/checker.rs"
sub(d, f, "    &&& b.lin == a.lin\n", "")
