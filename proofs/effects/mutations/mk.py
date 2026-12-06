# DESC: multi rule: drop the `k` condition (a copy can resume its `once` continuation).
# EXPECT: 189 verified, 2 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/checker.rs"
sub(d, f, "    &&& !(ss.k && sig.kmode is Some && sig.kmode != Some(Mode::Multi))\n", "")
