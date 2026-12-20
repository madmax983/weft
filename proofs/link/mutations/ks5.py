# DESC: `spec_aborts_first`: the first perform of a cancel can be through a stop capability.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"            &&& !crate::eff_embed::v_is_stop(p.blocks[c as int].sig, cap as int)\n","")
sub(d,f,"matches!(p.effs[e][*op], OpMode::Once) && !crate::eff_embed::is_stop(&b.sig, *cap)","matches!(p.effs[e][*op], OpMode::Once)")
