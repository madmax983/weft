# DESC: `spec_eff_ok`: the main block can be near (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_embed.rs"
sub(d,f,"    &&& !p.blocks[p.main as int].sig.near\n","")
