# DESC: Fact copies: `spec_map_of` does not relate the node map to the island (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/copies.rs"
sub(d,f,'    &&& spec_index_of(spec_pos(nodes) + landings, r.node_of@)\n','')
