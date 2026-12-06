# DESC: Effects glue validation, tokens: a use of a token need not have a Consume in the chain (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""        &&& crate::flows::spec_uses(f, v, n) ==> spec_use_at(blk, at.first as int, at.len as int, s as nat)
""","")
