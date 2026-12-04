# DESC: B1+: a `BorrowPath` gives the root group (`post` drops the path).
# EXPECT: 214 verified, 3 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/model.rs",
    "Instr::BorrowPath { dst, x, path } => SState { vars: ss.vars.insert(dst, Group { root: x, path }), ..ss },",
    "Instr::BorrowPath { dst, x, path } => SState { vars: ss.vars.insert(dst, Group { root: x, path: Seq::empty() }), ..ss },")
