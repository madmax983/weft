# DESC: Effects glue validation spec: a live value in a slot can be at the end of its scope (no `unconsumed` check; spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""            &&& !crate::flows::spec_has(f.scope_end@, v, n)
            &&& crate::flows::spec_rebound_at""","""            &&& crate::flows::spec_rebound_at""")
