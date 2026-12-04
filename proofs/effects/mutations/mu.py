# DESC: model: the unwinder drops only a fresh `once` continuation, not a `multi` one.
# EXPECT: 167 verified, 1 error
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/model.rs"
sub(d, f, "    unwinding(s) && s.pending.last() is Code && holds_fresh(s, pf(s)) && s2 == do_drop(s)\n", "    unwinding(s) && s.pending.last() is Code && pf(s).k is Some && fresh_once(s, pf(s).k->0) && s2 == do_drop(s)\n")
