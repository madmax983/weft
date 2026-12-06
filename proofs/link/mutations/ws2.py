# DESC: W0301 search: `var_reach` uses the search of the whole graph also when a kill node is in it.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/w0301_search.rs"
sub(d,f,'''            if whole && c.reach[si][kl[k]] {
                whole = false;
            }''','')
