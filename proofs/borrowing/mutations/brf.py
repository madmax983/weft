# DESC: B1rc: the group of the handle in a witness can be its root group (no `q.len() > 0` in `wit`).
# EXPECT: 428 verified, 1 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/rc.rs",
    "    &&& q.len() > 0\n    &&& s.contains(Group { root: h, path: q })\n",
    "    &&& s.contains(Group { root: h, path: q })\n")
