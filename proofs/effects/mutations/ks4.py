# DESC: kept slots: a perform through any capability spares a value in a kept slot.
# EXPECT: 227 verified, 1 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/checker.rs"
sub(d, f, "Mode::Once ==> abort_rule(sig, ss, is_stop(sig, cap as int))", "Mode::Once ==> abort_rule(sig, ss, true)")
