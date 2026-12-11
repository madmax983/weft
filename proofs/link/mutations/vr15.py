# DESC: W0203: `arg_outside` reads only the first fact with the key of the parameter (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/sig_rules.rs"
sub(d,f,'                inside = true;\n            }\n            y += 1;\n','                inside = true;\n            }\n            y = idx.p.len();\n')
