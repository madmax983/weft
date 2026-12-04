# DESC: `inside_stated` does not check that only stable steps follow a plain stated place (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/places.rs"
sub(d,f,"        spec_within(a, d) && !spec_crosses_unstable(d.len() as int, a)\n","        spec_within(a, d)\n")
sub(d,f,"        within(a, d) && !crosses_unstable(d.len(), a)\n","        within(a, d)\n")
