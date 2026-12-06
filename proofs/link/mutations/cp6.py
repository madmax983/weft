# DESC: Fact copies: `spec_graph_of` lets the copy leave out a rebound variable (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/copies.rs"
sub(d,f,'0 <= n < r.nodes ==> (#[trigger] g.nodes@[n].kill@.contains(x) <==> crate::flows::spec_has(r.rebound_at@, x as int, n))','0 <= n < r.nodes ==> (#[trigger] g.nodes@[n].kill@.contains(x) ==> crate::flows::spec_has(r.rebound_at@, x as int, n))')
