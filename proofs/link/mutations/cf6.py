# DESC: B2+ spec and exec: a `CopyClo` can copy a wide closure value into one that is not wide (`spec_kinds_ok`, `kinds_ok`).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"            &&& (!spec_is_wide(wd, dst) ==> !spec_is_wide(wd, src))\n", "")
sub(d,f,"            if !is_wide(wd, *dst) && is_wide(wd, *src) {", "            if false {")
