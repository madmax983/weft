# DESC: W0301 search: `var_hits` uses the region of the caller with no check.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/w0301_search.rs"
sub(d,f,'if closed_back(pred, xs.as_slice(), used, kl, &mut sp.killm, &mut sp.tgtm, &mut sp.regm) {','if xs.len() < usize::MAX {')
