# DESC: `has_pair` looks up the key with 0 as its second value (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/pair_index.rs"
sub(d,f,'    let r = find(keys, &x.p, &k);','    let r = find(keys, &x.p, &(k.0, 0));')
