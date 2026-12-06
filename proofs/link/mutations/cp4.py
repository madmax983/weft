# DESC: Fact copies: `flags_of` leaves out the flag of the first index (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/copies.rs"
sub(d,f,'        m.set(x, true);','        if k > 0 {\n            m.set(x, true);\n        }')
