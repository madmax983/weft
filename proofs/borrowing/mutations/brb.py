# DESC: B1rc: `gc` frees an object that a handle still holds.
# EXPECT: 428 verified, 1 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/rc.rs",
    "            &&& forall|h: Local| #[trigger] rs.held.contains_key(h) ==> rs.held[h] != a\n            &&& step(rs.v, Instr::Free { x: k + a }, rs2.v)\n            &&& rs2.og == rs.og.remove(a)\n            &&& rs2.held == rs.held\n        }\n}",
    "            &&& step(rs.v, Instr::Free { x: k + a }, rs2.v)\n            &&& rs2.og == rs.og.remove(a)\n            &&& rs2.held == rs.held\n        }\n}")
