# DESC: `ir_rc`: a reference to a handle itself can have a group below the root of the handle (`spec_cell_arg`; spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_rc.rs"
sub(d,f,"    &&& b.groups@[w as int]@[0].path@.len() == 0\n","")
sub(d,f," && b.groups[w][0].path.len() == 0\n        && !b.groups[w][0].wild\n","\n        && !b.groups[w][0].wild\n")
