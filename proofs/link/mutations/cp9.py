# DESC: Fact copies: `spec_flow_of` does not relate the flags of `may_abort` to the rows (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/copies.rs"
sub(d,f,'    &&& forall|i: int| #[trigger] crate::flows::spec_flag(f.may_abort@, i) == spec_item(r.may_abort@, i)\n','')
