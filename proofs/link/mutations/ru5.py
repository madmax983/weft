# DESC: at a `resume`, `spec_copy_point` and `copy_point` count the whole environment, not only the effects that the `resume` passes up (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"            crate::eff_embed::v_resume_ups(sig, a.env),\n            OpMode::Multi,","            a.env,\n            OpMode::Multi,")
sub(d,f,"            Some(ups) => any_multi(p, ups.as_slice()),\n","            Some(_) => any_multi(p, a.env.as_slice()),\n")
