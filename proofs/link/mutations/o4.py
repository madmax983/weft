# DESC: `inside_stated` holds for a wildcard place with no base (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/places.rs"
sub(d,f,"            Some(b) => spec_within(a, b),\n            None => false,","            Some(b) => spec_within(a, b),\n            None => true,")
sub(d,f,"            Some(b) => within(a, b),\n            None => false,","            Some(b) => within(a, b),\n            None => true,")
