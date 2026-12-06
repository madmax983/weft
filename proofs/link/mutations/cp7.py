# DESC: Fact copies: `spec_rows_closed` does not stop at a node that rebinds the variable (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/copies.rs"
sub(d,f,'        0 <= p < r.nodes && s.contains(p) && !crate::flows::spec_has(r.rebound_at@, v as int, p) && #[trigger] crate::flows::spec_has(\n            r.cfg_edge@,','        0 <= p < r.nodes && s.contains(p) && #[trigger] crate::flows::spec_has(\n            r.cfg_edge@,')
