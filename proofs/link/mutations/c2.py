# DESC: `cell_errors` does not check the state of a root against the state at the end of its predecessor (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_cells.rs"
sub(d,f,"                        if !sub(ts, &cur, Ghost(n as nat)) {\n","                        if false && !sub(ts, &cur, Ghost(n as nat)) {\n")
