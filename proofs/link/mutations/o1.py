# DESC: `overlaps` checks only that `p` can be a prefix of `q` (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/places.rs"
sub(d,f,"    spec_may_prefix(p, q) || spec_may_prefix(q, p)\n}","    spec_may_prefix(p, q)\n}")
sub(d,f,"    may_prefix(p, q) || may_prefix(q, p)\n}","    may_prefix(p, q)\n}")
