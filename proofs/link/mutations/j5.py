# DESC: L4 spec and exec: a `fail` perform needs no `on abort` (`v_perform_ok`, `instr_ok`).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_embed.rs"
sub(d,f,"""    &&& p.effs[e as int][op as int] == OpMode::Fail ==> v_abort_rule(sig, a.lin, v_is_stop(sig, cap as int))
""","")
sub(d,f,"""                OpMode::Once | OpMode::Fail => abort_rule(sig, a.lin.as_slice(), is_stop(sig, *cap)),""","""                OpMode::Once => abort_rule(sig, a.lin.as_slice(), is_stop(sig, *cap)),
                OpMode::Fail => true,""")
