# DESC: `task_flags`: the list `nonportable` has the flags `uniq` (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/tables.rs"
sub(d,f,'    let nonportable = flag_col(&t.vars, 4);','    let nonportable = flag_col(&t.vars, 5);')
