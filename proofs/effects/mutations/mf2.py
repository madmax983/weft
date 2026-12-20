# DESC: drop the abort rule at a suspension point that passes up a `fail` operation.
# EXPECT: 227 verified, 1 error
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/checker.rs", "    &&& any_mode(prog, ups, Mode::Fail) ==> abort_rule(sig, after, own)\n", "")
