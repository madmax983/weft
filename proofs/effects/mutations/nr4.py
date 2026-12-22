# DESC: near rule: each capability of a near block is near (not only the last one).
# EXPECT: 254 verified, 1 error
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/checker.rs"
sub(d, f, "    sig.near && cap + 1 == sig.caps.len()", "    sig.near")
