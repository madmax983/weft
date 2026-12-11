# DESC: W0705: the keys of `outside3` do not hold the number of the name (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_names.rs"
sub(d,f,'        r.push((l[i].0.ix(), l[i].1, ids[i]));','        r.push((l[i].0.ix(), l[i].1, 0));')
