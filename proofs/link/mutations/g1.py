# DESC: `linear_violations` ignores `empty_at`: a new value with no linear part is live (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/flows_linear.rs"
sub(d,f,"            mark(&mut gen, em[v].as_slice(), false);\n","")
