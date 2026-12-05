# DESC: W0504 exec: `resume_allowed` allows a clause of `fail` (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_embed.rs"
sub(d,f,"""        Some(OpMode::Once | OpMode::Multi) => true,
        Some(OpMode::Fail) | None => false,""","""        Some(OpMode::Once | OpMode::Multi | OpMode::Fail) => true,
        None => false,""")
