# DESC: Certificates: `maps_fit` does not check that body `k` has map `k` (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/cert.rs"
sub(d,f,"""                if i != k {""","""                if false && i != k {""")
