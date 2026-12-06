# DESC: W0301 search: `closed_back` does not check that the region holds each target.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/w0301_search.rs"
sub(d,f,'''        if !regm[targets[k]] {
            ok = false;
        }''','')
