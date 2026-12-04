# DESC: `fork_multi` gives a fresh record, not the state of the original (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/lifecycle.rs"
sub(d,f,"            r is Some ==> r->0 == *self,","            r is Some ==> r->0.state == ContState::Fresh && r->0.multi == self.multi,")
sub(d,f,"            _ => Some(Self { state: self.state, multi: self.multi }),","            _ => Some(Self { state: ContState::Fresh, multi: self.multi }),")
