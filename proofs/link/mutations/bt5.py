# DESC: Input facts: `s_step_pairs` does not need each pair of `step_within` (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/input_facts.rs"
sub(d,f,'    &&& forall|a: int, b: int| #[trigger] s_step_within(t, a, b) ==> s_has_pair(r, a, b)\n','')
