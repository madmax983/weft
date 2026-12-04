# DESC: L4 spec: an edge can add `k` (`v_flows` without `b.k ==> a.k`).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_embed.rs"
sub(d,f,"""    &&& b.lin == a.lin
    &&& b.k ==> a.k
}""","""    &&& b.lin == a.lin
}""")
