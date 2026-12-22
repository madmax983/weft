# DESC: `v_handle_ok`: a near body without the check that the clauses resume first (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_embed.rs"
sub(d,f,"    &&& bs.near ==> v_near_clauses(p, clauses)\n","")
