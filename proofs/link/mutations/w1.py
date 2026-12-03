# DESC: `edge_errors` does not check the cleanup side of a normal edge (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_wf.rs"
sub(d,f,"        } else if b.blocks[s].cleanup != blk.cleanup {\n","        } else if false && b.blocks[s].cleanup != blk.cleanup {\n")
