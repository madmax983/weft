# DESC: `pair_index` gives an empty index (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/pair_index.rs"
sub(d,f,'    PairIndex { p: sort_index(keys) }','    PairIndex { p: Vec::new() }')
