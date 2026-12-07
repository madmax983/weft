# DESC: `ir_rc`: a borrow through a handle can borrow from any local (no `x == spec_hroot(rc, h)`, spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_rc.rs"
sub(d,f,"                EmbedInstr::BorrowPath { dst, x, .. } => x == spec_hroot(rc, h) && spec_has_handle(b, dst, h),\n","                EmbedInstr::BorrowPath { dst, x, .. } => spec_has_handle(b, dst, h),\n")
sub(d,f,"                            Some(r) => *x == r && has_handle(b, *dst, h),\n","                            Some(_) => has_handle(b, *dst, h),\n")
