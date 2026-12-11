# DESC: Held: the start is not a store of an unknown value when `held` is not a parameter with the home (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_held.rs"
sub(d,f,"""((n == 0 && !spec_param_home(b, homes, held, x))
                || spec_stores_other""","""(spec_stores_other""")
sub(d,f,"""((k == 0 && !ph) || stores_other""","""(stores_other""")
