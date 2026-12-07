# DESC: W0801: `s_forwards` forgets the rule of `sim_root(H)` (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_names.rs"
sub(d,f,'    &&& (t.handlers@[h.spec_ix() as int].sim_root || sv2(t.clause_performs@).contains((h, s_handler_effect(t, h))))','    &&& sv2(t.clause_performs@).contains((h, s_handler_effect(t, h)))')
