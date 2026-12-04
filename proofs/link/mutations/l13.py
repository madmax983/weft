# DESC: `fork_multi` gives a fresh record, not the state of the original (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/lifecycle.rs"
sub(d,f,"            r == *self,\n    {\n        Self { state: self.state, multi: self.multi }","            r.state == ContState::Fresh && r.multi == self.multi,\n    {\n        Self { state: ContState::Fresh, multi: self.multi }")
