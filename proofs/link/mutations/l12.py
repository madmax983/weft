# DESC: `fork_multi` makes the copy `multi` (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/lifecycle.rs"
sub(d,f,"            r == *self,\n    {\n        Self { state: self.state, multi: self.multi }","            r.state == self.state && r.multi,\n    {\n        Self { state: self.state, multi: true }")
