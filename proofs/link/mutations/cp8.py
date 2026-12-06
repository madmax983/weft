# DESC: Fact copies: `spec_w_of` does not relate `owner` to the rows (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/copies.rs"
sub(d,f,'    &&& w.owner@ == r.owner@\n','')
