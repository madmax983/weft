# DESC: vrules: `pair_index` links no key to the key before it in its bucket (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/pair_index.rs"
sub(d,f,'        next.push(head[h]);','        next.push(NONE);')
