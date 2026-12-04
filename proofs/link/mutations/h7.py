# DESC: The changers of a root do not have the nodes that lend a place of it (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/w0301.rs"
sub(d,f,"        while k < le[n].len()\n","        while k < le[n].len() && false\n")
