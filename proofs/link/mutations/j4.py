# DESC: L4 spec and exec: a suspension point that passes up a `fail` operation needs no `on abort` (`v_susp_ok`, `susp_ok`).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_embed.rs"
sub(d,f,"""    &&& v_any_mode(p, ups, OpMode::Fail) ==> v_abort_rule(sig, after.lin, own)
""","")
sub(d,f,"""    let fail_ok = !any_mode(p, ups, OpMode::Fail) || abort_rule(sig, after.lin.as_slice(), own);""","""    let fail_ok = true;""")
