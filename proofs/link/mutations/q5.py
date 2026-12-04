# DESC: L4 spec: a call keeps the moved slots live in the caller (`v_remove_moves`).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_embed.rs"
sub(d,f,"""    Seq::new(lin.len(), |s: int| if moves.contains(s as nat) { None } else { lin[s] })""","""    Seq::new(lin.len(), |s: int| lin[s])""")
