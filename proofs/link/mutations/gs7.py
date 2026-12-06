# DESC: Glue inputs: `eff_same_verdict` does not compare `abort_unhandled` (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/glue.rs"
sub(d,f,"""    let ok = unc && ovw && abt && uam && lam;""","""    let ok = unc && ovw && uam && lam;""")
