# DESC: (F16) the validator: a `return` counts as a use of a continuation, as a `resume` and a `capture` do (`eff_refine.rs`, spec): W0501 of the spec is not proved.
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""    i is Resume || i is Capture
}""","""    i is Resume || i is Capture || i is Return
}""")
