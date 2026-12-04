# DESC: B2+: a call with closure arguments does not pass their captured groups (`hcall_groups` is only `arg_groups`).
# EXPECT: 190 verified, 3 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/model.rs",
    "    arg_groups(ss, args) + cat_clos(ss.clos, cs)\n",
    "    arg_groups(ss, args)\n")
