# DESC: Wide closure values: a mutable item can be in a shared item of a cover (`in_item` does not compare the flags).
# EXPECT: 457 verified, 3 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/multi.rs",
    "    &&& x.0.subset_of(a[j].0)\n    &&& (x.1 ==> a[j].1)\n}",
    "    &&& x.0.subset_of(a[j].0)\n}")
