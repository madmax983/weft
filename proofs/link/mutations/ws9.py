# DESC: W0301 search: `var_hits` keeps the gen nodes of a reference with `writes_via` in the cache (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/w0301_search.rs"
sub(d,f,'''    if !fast && cached && wrow.len() == 0 {
        match got {''','''    if !fast && cached {
        match got {''')
