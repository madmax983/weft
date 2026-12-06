# DESC: Effects glue validation, linear uses: the slot of a used linear value can be live at the first node when the value is moved (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""        &&& a0.lin[s as int] is Some ==> !crate::flows_moves::spec_moved(f, v, n)
""","")
