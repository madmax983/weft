# DESC: W0301 search: `spec_cache_ok` does not hold the sorted index of the place lists (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/w0301_search.rs"
sub(d,f,'    &&& s_runs(c.keys@, c.index)\n','')
