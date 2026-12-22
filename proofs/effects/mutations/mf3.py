# DESC: drop the abort rule at a `fail` perform.
# EXPECT: 254 verified, 1 error
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/checker.rs", "            &&& prog.effs[ss.env[cap as int]][op as int] == Mode::Fail ==> abort_rule(sig, ss, is_stop(sig, cap as int))\n", "")
