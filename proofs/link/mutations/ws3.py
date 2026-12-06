# DESC: W0301 search: `gen_list` counts a mutation at a node with `writes_via`.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/w0301_search.rs"
sub(d,f,'if (x.mutation.is_some() && !via[x.node]) || x.other.is_some() {','if x.mutation.is_some() || x.other.is_some() {')
