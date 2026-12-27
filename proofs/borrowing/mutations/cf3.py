# DESC: Wide closure values: an `Invoke` with a result through a captured reference can run a wide closure value (`wide_ok`).
# EXPECT: 459 verified, 1 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/multi.rs",
    "            Some(r) => r.arg >= args.len() ==> !w.contains(clo),",
    "            Some(r) => true,")
