# DESC: (c) drop the abort rule at a `once` perform.
# EXPECT: 225 verified, 3 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/checker.rs"
sub(d, f, "            &&& prog.effs[ss.env[cap as int]][op as int] == Mode::Once ==> abort_rule(sig, ss, is_stop(sig, cap as int))\n", "")
