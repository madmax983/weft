# DESC: Sorted index: `msort` forgets the position of a range of one key (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/sorted.rs"
sub(d,f,'            r.push(lo);\n','')
