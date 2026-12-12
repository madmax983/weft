# DESC: Growing index: `runs_find` gives the first position of the run (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/sorted.rs"
sub(d,f,'            return Some(run[lo]);','            return Some(run[0]);')
