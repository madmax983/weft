# DESC: `gen_missing` does not check the closure values whose captured groups a node invalidates (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"                    if !found && inv_group(","                    if false && inv_group(")
