# DESC: kept slots: a perform through any capability spares a value in a kept slot.
# EXPECT: 261 verified, 1 error
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/checker.rs"
sub(d, f, "Mode::Once && !near_cap(sig, cap as int) ==> abort_rule(sig, ss, is_stop(sig, cap as int))", "Mode::Once && !near_cap(sig, cap as int) ==> abort_rule(sig, ss, true)")
