# DESC: B2+: `JoinClo` does not change the closure groups of the check (`post`): `cdst` keeps its old groups.
# EXPECT: 342 verified, 5 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/model.rs",
    "        Instr::JoinClo { cdst, cs } => SState { clos: join_clos(ss.clos, cdst, cs), ..ss },",
    "        Instr::JoinClo { cdst, cs } => ss,")
