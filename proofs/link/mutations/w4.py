# DESC: L4 spec: a handle keeps the moved slots live in the site (`v_post`).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_embed.rs"
sub(d,f,"""            env: a.env + v_handle_rets(p, a.env, eff, body),
            lin: v_remove_moves(a.lin, moves),
""","""            env: a.env + v_handle_rets(p, a.env, eff, body),
""")
