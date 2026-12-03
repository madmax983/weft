# DESC: `cell_errors` does not check that the local of a use has a cell (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_cells.rs"
sub(d,f,"            CellOp::Use(l) => l < n && get(cur, Ghost(n as nat), l),\n","            CellOp::Use(l) => true,\n")
