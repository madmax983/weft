# DESC: the `Resume` rule of `v_instr_ok` does not need the indexes of `rups` in the environment (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_embed.rs"
sub(d,f,"            &&& v_rups_in(sig, a.env)\n            &&& v_susp_ok(","            &&& v_susp_ok(")
