# DESC: vrules: `pinned` goes along `spawns_in` in the wrong direction (a task that a pinned task starts).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/task_modes.rs"
sub(d,f,'    let succ = group(n, n, &rows, true);','    let succ = group(n, n, &rows, false);')
