# DESC: Glue inputs: `spec_eff_same` does not compare `live_across_multi` (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/glue.rs"
sub(d,f,"""    &&& forall|v: int| #![trigger spec_lam_any(a, v)] #![trigger spec_lam_any(b, v)] spec_lam_any(a, v) == spec_lam_any(b, v)
}""","""}""")
