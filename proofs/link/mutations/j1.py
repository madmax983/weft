# DESC: W0504 spec: `resume` needs only a clause, also of a `fail` operation (`v_resume_allowed` without the mode).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_embed.rs"
sub(d,f,"""    kmode is Some && kmode != Some(OpMode::Fail)
}""","""    kmode is Some
}""")
