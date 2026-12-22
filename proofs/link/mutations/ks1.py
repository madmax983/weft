# DESC: `v_perform_ok`: a perform through any capability spares a value in a kept slot (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_embed.rs"
sub(d,f,"OpMode::Once && !v_near_cap(sig, cap) ==> v_abort_rule(sig, a.lin, v_is_stop(sig, cap as int))","OpMode::Once && !v_near_cap(sig, cap) ==> v_abort_rule(sig, a.lin, true)")
