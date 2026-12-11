# DESC: effect names: `s_rows_ok` does not bound the count of performs (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_names.rs"
sub(d,f,'    &&& h.performs@.len() < usize::MAX\n','')
