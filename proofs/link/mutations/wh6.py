# DESC: W0301 search: `find_row` gives entry 0 for each key that the index finds (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/w0301_search.rs"
sub(d,f,'    let r = runs_find(x, keys, &k);\n','    let r = match runs_find(x, keys, &k) {\n        Some(_) => Some(0),\n        None => None,\n    };\n')
