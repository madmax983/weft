# DESC: W0301 search: `var_hits` uses the gen nodes of the cache also for a reference with `writes_via` (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/w0301_search.rs"
sub(d,f,'''    let fast = cached && wrow.len() == 0 && cache.gok[idx];''','''    let fast = cached && cache.gok[idx];''')
