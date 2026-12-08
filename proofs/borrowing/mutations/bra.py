# DESC: B1rc: a witness through a handle does not need the group of the object root (`wit`).
# EXPECT: 428 verified, 1 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/rc.rs",
    "    &&& s.contains(Group { root: rs.og[rs.held[h]], path: g.path })\n",
    "")
