# DESC: `cell_errors` walks into a block that is not a root a second time, from another edge (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_cells.rs"
sub(d,f,"                    } else if seen[t] || budget == 0 {\n","                    } else if budget == 0 {\n")
