# DESC: at a `resume`, `spec_abort_point` and `abort_point` count the whole environment, not only the effects that the `resume` passes up (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"            crate::eff_embed::v_resume_ups(sig, a.env),\n            OpMode::Once,","            a.env,\n            OpMode::Once,")
sub(d,f,"            Some(ups) => any_once(p, ups.as_slice()),\n","            Some(_) => any_once(p, a.env.as_slice()),\n")
