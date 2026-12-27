# DESC: `spec_kinds_ok` drops the rule that a `MkClosure` gives the captured references of its closure value, or a list that covers them (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"            &&& spec_cap_sub(spec_caps(cl, clo), caps@, spec_is_wide(wd, clo))\n","")
sub(d,f,"            cap_sub(cap_list(cl, *clo), caps.as_slice(), is_wide(wd, *clo))\n","            true\n")
