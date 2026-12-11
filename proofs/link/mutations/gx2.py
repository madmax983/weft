# DESC: Effect names: `names_of` makes each name a new distinct name (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_names.rs"
sub(d,f,'            !<&String as SortKey>::le(&cur, &reps[reps.len() - 1])\n','            true\n')
