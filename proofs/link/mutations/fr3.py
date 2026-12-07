# DESC: Row form: `spec_rows_of` does not fix `uses` (link only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/tables.rs"
sub(d,f,'    &&& r.uses@ == crate::ids::spec_ix2(t.uses@)\n','')
