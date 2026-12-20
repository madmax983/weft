# DESC: `v_call_ok`: a stop capability of the callee need not be one of the caller (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_embed.rs"
sub(d,f,"    &&& forall|j: int| 0 <= j < caps.len() && #[trigger] v_is_stop(cs, j) ==> v_is_stop(sig, caps[j] as int)\n","")
