# DESC: Fact copies: `copy_of` leaves out the first row (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/copies.rs"
sub(d,f,'        o.push(r[i]);\n','        if i > 0 {\n            o.push(r[i]);\n        }\n')
