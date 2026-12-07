# DESC: W0301 search: `keep_gens` keeps the first gen set in place of the gen set of the entry (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/w0301_search.rs"
sub(d,f,'''    cache.gsi.set(idx, si);''','''    cache.gsi.set(idx, 0);''')
