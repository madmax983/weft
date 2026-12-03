# DESC: `write_through` gives `writes_via` with no `below` check (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/factgen.rs"
sub(d,f,"if !a.places.is_empty() && all_below(a.places.as_slice(), ds, below) {","if !a.places.is_empty() {")
