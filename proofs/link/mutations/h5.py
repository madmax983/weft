# DESC: `candidates` takes the changers of the first root only (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/w0301.rs"
sub(d,f,"            if !dup {\n","            if !dup && i == 0 {\n")
