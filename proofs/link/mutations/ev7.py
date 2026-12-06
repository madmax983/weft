# DESC: Effects glue validation spec: a value that moves into a task need not be live with no `on abort` at the node (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""            &&& a0.lin[s as int] == Some(false)
            &&& spec_cancels_at""","""            &&& spec_cancels_at""")
