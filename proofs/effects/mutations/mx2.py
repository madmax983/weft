# DESC: a local copy: the multi rule at a suspension point only when no passed-up effect has a `once` operation.
# EXPECT: 260 verified, 2 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/checker.rs"
sub(d, f, "    &&& any_mode(prog, ups, Mode::Multi) ==> all_many(sig, after)\n", "    &&& any_mode(prog, ups, Mode::Multi) && !any_mode(prog, ups, Mode::Once) ==> all_many(sig, after)\n")
