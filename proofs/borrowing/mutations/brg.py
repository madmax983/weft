# DESC: B1rc: `adopt` makes an object of an allocation that a local holds.
# EXPECT: 428 verified, 1 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/rc.rs",
    "            &&& forall|x: Local| #[trigger] rs.v.locals.contains_key(x) ==> rs.v.locals[x] != a\n            &&& rs2 == RState {",
    "            &&& rs2 == RState {", 2)
