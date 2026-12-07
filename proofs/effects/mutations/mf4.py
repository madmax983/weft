# DESC: multi rule: the `k` condition counts only a `once` continuation, not a `fail` one.
# EXPECT: 200 verified, 1 error
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/checker.rs", "    &&& !(ss.k && sig.kmode is Some && sig.kmode != Some(Mode::Multi))\n", "    &&& !(ss.k && sig.kmode == Some(Mode::Once))\n")
