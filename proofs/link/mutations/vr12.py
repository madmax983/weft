# DESC: vrules: the spec `s_pin_closed` forgets the rule `pinned(T) :- spawns_in(T, U), pinned(U)`.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/task_modes.rs"
sub(d,f,'    &&& forall|t: int| #[trigger] s_pin_base(f, t) ==> s.contains(t)\n    &&& forall|k: int|\n        0 <= k < f.spawns_in@.len() && s.contains((#[trigger] f.spawns_in@[k]).1.spec_ix() as int) ==> s.contains(\n            f.spawns_in@[k].0.spec_ix() as int,\n        )\n','    &&& forall|t: int| #[trigger] s_pin_base(f, t) ==> s.contains(t)\n')
