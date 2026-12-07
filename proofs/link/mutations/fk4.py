# DESC: (F16) the exec `eff_check` accepts a `capture` with no `k` (`eff_embed.rs`, exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_embed.rs"
sub(d,f,"""        EffInstr::Capture => a.k && resume_allowed(sig.kmode),""","""        EffInstr::Capture => resume_allowed(sig.kmode),""")
