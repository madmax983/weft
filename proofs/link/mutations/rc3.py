# DESC: `ir_rc`: a node that is not a borrow through a handle can free a group root (`spec_plain`, spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_rc.rs"
sub(d,f,"        EmbedInstr::Free { x } => x < nl && !spec_is_root(rc, x),\n","        EmbedInstr::Free { x } => x < nl,\n")
sub(d,f,"        EmbedInstr::Free { x } => *x < nl && !is_root(rc, *x),\n","        EmbedInstr::Free { x } => *x < nl,\n")
