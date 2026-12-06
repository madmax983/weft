# DESC: Effects glue validation, the part on the facts: each variable with a slot counts as decided by the model (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""    ||| spec_lin_slot(f, r, at, v)
}""","""    ||| spec_lin_slot(f, r, at, v)
    ||| spec_slot(r, at.frame as int, v) is Some
}""")
sub(d,f,"""    Some(token || cont || lin)""","""    Some(token || cont || lin || slot)""")
