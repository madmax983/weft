# DESC: near perform: a cancel can come at a near perform.
# EXPECT: 251 verified, 4 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/model.rs"
sub(d, f, "perform_ok_dyn(prog, s, cap, op, j) && !near_at(prog, s, cap, op, j) && s2 == do_cancel(s, j)", "perform_ok_dyn(prog, s, cap, op, j) && s2 == do_cancel(s, j)")
