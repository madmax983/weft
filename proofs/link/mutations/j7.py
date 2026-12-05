# DESC: L4 spec and exec: the multi rule counts only a `once` continuation, not a `fail` one (`v_all_many`, `all_many`).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_embed.rs"
sub(d,f,"""    &&& !(a.k && sig.kmode is Some && sig.kmode != Some(OpMode::Multi))""","""    &&& !(a.k && sig.kmode == Some(OpMode::Once))""")
sub(d,f,"""!(a.k && sig.kmode.is_some() && !eq_kmode(sig.kmode, Some(OpMode::Multi)))""","""!(a.k && eq_kmode(sig.kmode, Some(OpMode::Once)))""")
