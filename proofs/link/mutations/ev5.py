# DESC: Effects glue validation spec: an abort point can take the slot of the live value (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,""" ) && !moves.contains(s) && !(""",""" ) && !(""")
sub(d,f,"""            any_once(p, caps.as_slice()) && !holds_nat(moves.as_slice(), s) && ""","""            any_once(p, caps.as_slice()) && """)
