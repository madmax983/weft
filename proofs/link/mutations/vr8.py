# DESC: vrules: W0403 does not look at `uniq(V)`.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/task_modes.rs"
sub(d,f,'        let hit_sm = fork && has_mut(f, &keys, &idx, x) && !flag(f.uniq, v.ix());','        let hit_sm = fork && has_mut(f, &keys, &idx, x);')
