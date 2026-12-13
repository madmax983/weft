# DESC: a `resume` is not an abort point (`spec_abort_point` and `abort_point` ignore the effects that it passes up).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"            crate::eff_embed::v_resume_ups(sig, a.env),\n            OpMode::Once,","            Seq::empty(),\n            OpMode::Once,")
sub(d,f,"            Some(ups) => any_once(p, ups.as_slice()),\n","            Some(_) => false,\n")
