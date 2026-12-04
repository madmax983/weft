# DESC: `witness` does not look at the frees of the node (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/w0301.rs"
sub(d,f,"        while j < frow.len()\n","        while j < frow.len() && false\n")
