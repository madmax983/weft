# DESC: Cover: `has_key` skips the last diagnostic key.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/verdict.rs"
sub(d,f,'    while j < have.len()\n        invariant','    while j + 1 < have.len()\n        invariant')
