# DESC: `sets_below` looks only at the first possible group of a mutable argument (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"            if below(&ms[a], &ps[p]) {\n","            if a == 0 && below(&ms[a], &ps[p]) {\n")
