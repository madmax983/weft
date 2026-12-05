# DESC: L4 exec: `instr_ok` checks the abort rule at a `multi` perform, not the multi rule (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_embed.rs"
sub(d,f,"""                OpMode::Multi => all_many(sig, a),""","""                OpMode::Multi => all_abortable(a.lin.as_slice()),""")
