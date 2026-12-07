# DESC: Typed errors: `hit_rows` gives (node, var).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/verdict.rs"
sub(d,f,'        r.push((h.var, h.node));','        r.push((h.node, h.var));')
