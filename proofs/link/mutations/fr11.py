# DESC: Row form: `rows3` drops the number of each fact of `call_arg`.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ids.rs"
sub(d,f,'        r.push((a.ix(), b.ix(), c as usize));\n','        r.push((a.ix(), b.ix(), 0));\n')
