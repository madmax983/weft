# DESC: `check_monotone` accepts ranks that go down along an edge (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/flows.rs"
sub(d,f,"            if rank[p] > rank[q] {\n                return false;\n            }\n","")
