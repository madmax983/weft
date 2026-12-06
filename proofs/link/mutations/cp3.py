# DESC: Fact copies: the copy of `call_arg` keeps the third value, not the second (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/copies.rs"
sub(d,f,'        o.push((e.0, e.1));','        o.push((e.0, e.2));')
