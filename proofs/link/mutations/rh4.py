# DESC: `ir_rc`: a move of a borrowed handle is in B1rc at each node that is not a `Call` (`spec_cell_call`; spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_rc.rs"
sub(d,f,"            0 <= k < args@.len() && (#[trigger] args@[k]).1 && spec_cell_arg(b, args@[k].0, h),\n        _ => false,\n","            0 <= k < args@.len() && (#[trigger] args@[k]).1 && spec_cell_arg(b, args@[k].0, h),\n        _ => true,\n")
