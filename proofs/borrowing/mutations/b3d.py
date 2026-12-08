# DESC: B3 to B1: `layout_cfg_no_uaf` without `inline_srcs_ok` (the source of a `Variant` need not be valid).
# EXPECT: 428 verified, 1 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/erase.rs",
    "        cfg_check(erase_cfg(c), ss0, ann),\n        inline_srcs_ok(c, ann),\n",
    "        cfg_check(erase_cfg(c), ss0, ann),\n")
