# DESC: `end` gives `scope_end` on a cleanup path too (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/factgen.rs"
sub(d,f,"        f.unwound = copy_all(vars);\n","        f.unwound = copy_all(vars);\n        f.scope_end = copy_all(vars);\n")
