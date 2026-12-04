# DESC: multi rule: a `once` continuation counts only if `k` (usable on each path), not `kmay`.
# EXPECT: 154 verified, 1 error
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/checker.rs"
sub(d, f, "    &&& !(ss.kmay && sig.kmode == Some(Mode::Once))\n", "    &&& !(ss.k && sig.kmode == Some(Mode::Once))\n")
