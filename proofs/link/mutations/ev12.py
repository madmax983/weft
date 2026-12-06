# DESC: Effects glue validation spec: the chain needs no `resume` where the facts use a continuation (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""        &&& crate::flows::spec_uses(f, v, n) ==> spec_has_resume(blk, at.first as int, at.len as int)
""","")
