# DESC: L4 spec: a perform does not need its capability in scope (`v_perform_ok` without `cap < env.len()`).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_embed.rs"
sub(d,f,"""    &&& cap < a.env.len()
    &&& e < p.effs.len()""","""    &&& e < p.effs.len()""")
