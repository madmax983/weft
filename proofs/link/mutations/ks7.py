# DESC: `v_clause_ok`: a clause can have stop capabilities (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_embed.rs"
sub(d,f,"    &&& p.blocks[c as int].sig.stops.len() == 0\n    &&& !p.blocks[c as int].sig.near\n}","    &&& !p.blocks[c as int].sig.near\n}")
