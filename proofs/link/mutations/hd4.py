# DESC: Held: a load does not need `held` to have the home of the root of the load (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_held.rs"
sub(d,f,"""    &&& spec_home_is(homes, held, x)
""","")
sub(d,f,"""    if !home_is(homes, held, x) {
        return false;
    }
""","")
