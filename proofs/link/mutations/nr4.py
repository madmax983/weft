# DESC: `v_near_cap`: each capability of a near block is near, not only the last one (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_embed.rs"
sub(d,f,"    sig.near && cap + 1 == sig.caps.len()","    sig.near")
