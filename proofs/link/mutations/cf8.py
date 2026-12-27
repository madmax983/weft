# DESC: B2+ spec and exec: the list of a closure value that is not wide only needs to cover the list that a `MkClosure` gives it (`spec_cap_sub`, `cap_sub`).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"            &&& spec_cap_sub(spec_caps(cl, clo), caps@, spec_is_wide(wd, clo))",
    "            &&& spec_cap_sub(spec_caps(cl, clo), caps@, true)")
sub(d,f,"            cap_sub(cap_list(cl, *clo), caps.as_slice(), is_wide(wd, *clo))",
    "            cap_sub(cap_list(cl, *clo), caps.as_slice(), true)")
