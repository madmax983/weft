# DESC: Certificates: `eff_cover_of` adds the nodes of each body, also of a body with a map (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/cert.rs"
sub(d,f,"""        if one.map.is_none() {""","""        if true {""")
