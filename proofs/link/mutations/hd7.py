# DESC: Held: the exec check accepts a load at the entry whose `held` is not a parameter with the home (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_held.rs"
sub(d,f,"""    if n == 0 && !ph {
        return false;
    }
""","")
