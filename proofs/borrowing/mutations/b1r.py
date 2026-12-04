# DESC: The `in` form: `ret_ok` does not need the anchor group to survive the call.
# EXPECT: 273 verified, 2 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/model.rs",
    "            &&& !killed(gs, anchor_group(gs[r.arg as int].0, r.up))\n",
    "")
