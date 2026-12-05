# DESC: `search` does not list a node that it marks (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/flows.rs"
sub(d,f,"                            out.set(q, true);\n                            work.push(q);\n                            touched.push(q);\n","                            out.set(q, true);\n                            work.push(q);\n")
