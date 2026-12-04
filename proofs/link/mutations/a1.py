# DESC: `accepts` does not check the uses in the fixpoint (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"            if out[n] && holds(b.nodes[n].uses.as_slice(), v) {\n","            if false && out[n] && holds(b.nodes[n].uses.as_slice(), v) {\n")
