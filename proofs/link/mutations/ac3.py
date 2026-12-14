# DESC: IR stores exec: `after_call` accepts the entry node (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_stores.rs"
sub(d,f,"    if n == 0 {\n        return false;\n    }\n    let mut p: usize = 0;","    let mut p: usize = 0;")
