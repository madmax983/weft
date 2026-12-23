# DESC: Owner homes exec: `home_owned` accepts a home with no owner row (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_held.rs"
sub(d,f,"        Some(_) => found,","        Some(_) => true,")
