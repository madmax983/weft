# DESC: L5b embedding: `env_e` adds no effect for a row that adds the effect.
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/sites_link.rs"
sub(d,f,"""        adds: if r.adds { set![e] } else { Set::empty() },""","""        adds: Set::empty(),""")
