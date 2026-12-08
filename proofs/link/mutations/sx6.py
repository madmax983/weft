# DESC: Sorted index: `find` does not check the key at the lower bound (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/sorted.rs"
sub(d,f,'    if lo < p.len() && K::le(&keys[p[lo]], k) {','    if lo < p.len() {')
