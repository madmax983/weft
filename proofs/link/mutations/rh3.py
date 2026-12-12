# DESC: `ir_rc`: `cell_call` accepts a shared argument that is a reference to the handle (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_rc.rs"
sub(d,f,"                if args[k].1 && cell_arg(b, args[k].0, h) {\n","                if cell_arg(b, args[k].0, h) {\n")
