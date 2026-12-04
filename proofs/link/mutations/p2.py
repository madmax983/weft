# DESC: The B1 group of a `BorrowPath` is the root group (`instr_groups_ok_l`; link only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/dataflow_link.rs"
sub(d,f,"Instr::BorrowPath { dst, x, path } => g.contains_key(dst) && g[dst] == Group { root: x, path },","Instr::BorrowPath { dst, x, path } => g.contains_key(dst) && g[dst] == Group { root: x, path: Seq::empty() },")
