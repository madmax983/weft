# DESC: vrules: `has_pair` does not compare the second value of a key (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/pair_index.rs"
sub(d,f,'        if c.0 == k.0 && c.1 == k.1 {','        if c.0 == k.0 {')
