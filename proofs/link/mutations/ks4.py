# DESC: `spec_abort_point`: a call that passes up only stop capabilities is an abort point also for a kept slot (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f," && !(crate::eff_embed::v_stops_only(sig, caps) && crate::eff_embed::v_is_kept(sig, s as int))","")
sub(d,f," && !(crate::eff_embed::stops_only(sig, passed.as_slice()) && kept)","")
