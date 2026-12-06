# DESC: W0301 search: `var_hits` skips a reference with no `rebound_at`.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/w0301_search.rs"
sub(d,f,'    if used.len() == 0 || ps.len() == 0 {\n','    if used.len() == 0 || ps.len() == 0 || kl.len() == 0 {\n')
