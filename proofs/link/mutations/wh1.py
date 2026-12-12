# DESC: Growing index: `runs_find` gives the position at the lower bound with no test of its key (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/sorted.rs"
sub(d,f,'        if lo < run.len() && K::le(&keys[run[lo]], k) {','        if lo < run.len() {')
