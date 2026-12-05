# DESC: L4 spec: the multi rule forgets `k` (a copy can resume its `once` continuation).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_embed.rs"
sub(d,f,"""    &&& v_no_lin(a.lin)
    &&& !(a.k && sig.kmode is Some && sig.kmode != Some(OpMode::Multi))
""","""    &&& v_no_lin(a.lin)
""")
