# DESC: W0301 search: the postcondition of `errors` says only that each hit is an error (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/w0301_search.rs"
sub(d,f,'            spec_hit(o.hits@, v as int, n) == crate::copies::spec_rows_error(*r, s.facts, v, n),\n','            spec_hit(o.hits@, v as int, n) ==> crate::copies::spec_rows_error(*r, s.facts, v, n),\n')
