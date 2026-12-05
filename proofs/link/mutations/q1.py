# DESC: L4 spec: `resume` does not need `k` (`v_instr_ok`).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_embed.rs"
sub(d,f,"""        VInstr::Resume => {
            &&& a.k
            &&& v_resume_allowed(sig.kmode)""","""        VInstr::Resume => {
            &&& v_resume_allowed(sig.kmode)""")
