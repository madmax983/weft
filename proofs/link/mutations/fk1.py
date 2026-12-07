# DESC: (F16) the mirror rule of `capture` does not need `k` (`eff_embed.rs`, spec).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_embed.rs"
sub(d,f,"""        VInstr::Capture => a.k && v_resume_allowed(sig.kmode),""","""        VInstr::Capture => v_resume_allowed(sig.kmode),""")
