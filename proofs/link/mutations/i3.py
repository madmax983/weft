# DESC: `reach_targets` gives the flags of the backward search, not of the forward search (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/flows.rs"
sub(d,f,"        out.push(fwd[t]);\n","        out.push(back[t]);\n")
