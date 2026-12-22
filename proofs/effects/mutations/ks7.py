# DESC: kept slots: at a point that passes up only stop capabilities, any live value needs no `on abort`.
# EXPECT: 253 verified, 2 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/checker.rs"
sub(d, f, "ss.lin.contains_key(sl) ==> ss.lin[sl] || is_kept(sig, sl)", "ss.lin.contains_key(sl) ==> true")
