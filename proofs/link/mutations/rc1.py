# DESC: `ir_rc`: a borrow through a handle needs a group of the handle, but its path can be empty (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_rc.rs"
sub(d,f,"        0 <= k < b.groups@[dst as int]@.len() && (#[trigger] b.groups@[dst as int]@[k]).root == h\n            && b.groups@[dst as int]@[k].path@.len() > 0\n","        0 <= k < b.groups@[dst as int]@.len() && (#[trigger] b.groups@[dst as int]@[k]).root == h\n")
sub(d,f,"            forall|k2: int| 0 <= k2 < k ==> !((#[trigger] gs@[k2]).root == h && gs@[k2].path@.len() > 0),\n","            forall|k2: int| 0 <= k2 < k ==> !((#[trigger] gs@[k2]).root == h),\n")
sub(d,f,"        if gs[k].root == h && gs[k].path.len() > 0 {\n","        if gs[k].root == h {\n")
