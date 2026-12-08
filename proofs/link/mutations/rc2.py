# DESC: `ir_rc`: only a group that is not a wildcard group is the root group of a handle (`spec_cell`, spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_rc.rs"
sub(d,f,"    spec_is_handle(rc, g.root) && g.path@.len() == 0\n","    spec_is_handle(rc, g.root) && g.path@.len() == 0 && !g.wild\n")
sub(d,f,"    g.root < rc.handle.len() && rc.handle[g.root].is_some() && g.path.len() == 0\n","    g.root < rc.handle.len() && rc.handle[g.root].is_some() && g.path.len() == 0 && !g.wild\n")
