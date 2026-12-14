# DESC: `v_handle_ok` does not need a quiet body for a clause with `rups` (spec only; the exec check stays).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_embed.rs"
sub(d,f,"    &&& v_rups_quiet(p, clauses, body)\n","")
