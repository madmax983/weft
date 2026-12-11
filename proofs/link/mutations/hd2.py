# DESC: Held: the load analysis does not count a store of another variable with the home (`spec_stores_other`; spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_held.rs"
sub(d,f,"""                || spec_stores_other(b, homes, n, x, held) || spec_touches(b, n, x)),""","""                || spec_touches(b, n, x)),""")
sub(d,f,"""stores_other(b, homes, k, x, held) || touches(b, k, x));""","""touches(b, k, x));""")
