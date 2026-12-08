# DESC: Gap 4: `ret_org` gives the origin of the argument to an `in` result too (`up` > 0).
# EXPECT: 428 verified, 1 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/modular.rs",
    "    if r.arg < xs.len() && r.up == 0 {",
    "    if r.arg < xs.len() {")
