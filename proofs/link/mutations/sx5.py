# DESC: Sorted index: the order of the pairs does not compare the second value (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/sorted.rs"
sub(d,f,'        a.0 < b.0 || (a.0 == b.0 && a.1 <= b.1)\n    }\n}','        a.0 <= b.0\n    }\n}')
