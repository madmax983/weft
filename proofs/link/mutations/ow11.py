# DESC: Owner homes: `borrow_one` of the certificate does not run `homes_owned` (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/cert.rs"
sub(d,f,"    if !homes_owned(rows, one.vars.as_slice(), one.pairs.as_slice()) {","    if false && !homes_owned(rows, one.vars.as_slice(), one.pairs.as_slice()) {")
