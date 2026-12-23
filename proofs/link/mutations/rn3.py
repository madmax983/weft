# DESC: Renews: `linear_violations` reports an overwrite of a live value also at a node of `renews_at` (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/flows_linear.rs"
sub(d,f,"""            push_hits(&mut ovw, v, oh[v].as_slice(), &live);""","""            push_hits(&mut ovw, v, ow[v].as_slice(), &live);""")
