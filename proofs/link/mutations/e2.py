# DESC: `embed_errors` does not check for a use where the variable can be unbound (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"                if holds(us.as_slice(), v) {\n","                if false && holds(us.as_slice(), v) {\n")
