# DESC: Fact copies: `index_of` leaves out the first row (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/copies.rs"
sub(d,f,'        m.set(n, Some(i));','        if k > 0 {\n            m.set(n, Some(i));\n        }')
