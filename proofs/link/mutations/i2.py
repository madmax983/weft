# DESC: `reach_targets` does not clear the flags of the forward search (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/flows.rs"
sub(d,f,"    mark(fwd, touched_f.as_slice(), false);\n","")
