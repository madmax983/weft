# DESC: `live_ok` does not check the locals after a `Free` (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"                if next[x] != next_live(&d.instr, row.as_slice(), x) {","                if next[x] != next_live(&d.instr, row.as_slice(), x) && !(d.instr is Free) {")
