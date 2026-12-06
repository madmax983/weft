# DESC: Effects glue validation spec: a live value in a slot need not have the `on abort` flag of its type (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""            &&& a0.lin[s as int] == Some(crate::flows_linear::spec_has_on_abort(f, v))
""","""            &&& a0.lin[s as int] is Some
""")
