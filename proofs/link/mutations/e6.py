# DESC: `has_group` compares only the roots of the groups of a binding, not the paths (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"        if s[j].root == root && path_is(s[j].path.as_slice(), path, extra) {\n","        if s[j].root == root {\n")
