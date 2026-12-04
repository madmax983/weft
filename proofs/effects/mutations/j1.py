# DESC: (b) the join keeps `k` at a target that one edge does not have (no conjunction).
# EXPECT: 153 verified, 2 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/checker.rs"
sub(d, f, "    &&& b.k ==> a.k\n", "")
