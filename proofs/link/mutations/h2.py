# DESC: `free_kills` does not check the overlap of a moved part (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/w0301.rs"
sub(d,f,"        if let WCause::MovePart(_) = e.cause {\n","        if false {\n")
