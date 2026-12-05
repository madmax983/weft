# DESC: L4 spec and exec: a `fail` perform needs no `on abort` (`v_perform_ok`, `instr_ok`).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_embed.rs"
sub(d,f,"""    &&& p.effs[e as int][op as int] == OpMode::Fail ==> v_all_abortable(a.lin)
""","")
sub(d,f,"""                OpMode::Once | OpMode::Fail => all_abortable(a.lin.as_slice()),""","""                OpMode::Once => all_abortable(a.lin.as_slice()),
                OpMode::Fail => true,""")
