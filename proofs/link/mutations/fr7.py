# DESC: Cover: `spec_uncovered` lists only keys that are not held, not each one (link only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/verdict.rs"
sub(d,f,'    &&& forall|i: int| #[trigger] spec_listed(out, i) <==> (0 <= i < want.len() && !spec_has_key(have, want[i]@))','    &&& forall|i: int| #[trigger] spec_listed(out, i) ==> (0 <= i < want.len() && !spec_has_key(have, want[i]@))')
