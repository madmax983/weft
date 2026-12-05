# DESC: L2-IR: a wildcard group of the mirror stands only for its base group (`den_at`).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/embed_link.rs"
sub(d,f,"    if wild {\n        &&& q.root == root as nat\n        &&& embed_path(path).is_prefix_of(q.path)\n        &&& fits(q.path)\n    } else {\n        q == Group { root: root as nat, path: embed_path(path) }\n    }\n","    q == Group { root: root as nat, path: embed_path(path) }\n")
