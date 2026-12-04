# DESC: `fork_multi` also forks a fresh `once` record (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/lifecycle.rs"
sub(d,f,"            r is None <==> (self.state == ContState::Fresh && !self.multi),\n","            r is Some,\n")
sub(d,f,"            ContState::Fresh if !self.multi => None,\n","")
