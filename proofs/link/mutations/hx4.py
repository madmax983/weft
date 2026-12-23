# DESC: Exact homes: `spec_borrow_body` of the certificate does not ask that the homes come from the pairs (`spec_homes_of`).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/cert.rs"
sub(d,f,"""    &&& crate::ir_held::spec_homes_of(b, pairs, homes)
""","")
