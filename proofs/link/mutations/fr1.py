# DESC: Row form: `rows2` swaps the two indices of a fact.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ids.rs"
sub(d,f,'        r.push((a.ix(), b.ix()));','        r.push((b.ix(), a.ix()));')
