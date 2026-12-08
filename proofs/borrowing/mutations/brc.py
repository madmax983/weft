# DESC: B1rc: each step of a node can take the object away from a handle (no `fp_handle` in `plain_step`).
# EXPECT: 428 verified, 1 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/rc.rs",
    "    &&& forall|h: Local| #[trigger] rs.held.contains_key(h) && !rs2.held.contains_key(h) ==> fp_handle(rs.v, i, h)\n",
    "")
