# DESC: vrules: W0406 looks up the aliased argument of parameter 0 of the call.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/sig_rules.rs"
sub(d,f,'        let found = has_pair(&keys, &idx, (x.0.ix(), x.1));','        let found = has_pair(&keys, &idx, (x.0.ix(), 0));')
