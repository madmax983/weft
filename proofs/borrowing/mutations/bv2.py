# DESC: B2+: `JoinClo` of the check (`post`) gives `cdst` the groups of the first closure value of `cs` only.
# EXPECT: 353 verified, 4 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/model.rs",
    "        Instr::JoinClo { cdst, cs } => SState { clos: join_clos(ss.clos, cdst, cs), ..ss },",
    "        Instr::JoinClo { cdst, cs } => SState { clos: join_clos(ss.clos, cdst, cs.take(1)), ..ss },")
