# DESC: B2+: `CopyClo` gives `dst` the groups of `src` also when `src` is not valid.
# EXPECT: 344 verified, 3 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/model.rs",
    "            clos: if ss.clos.contains_key(csrc) {\n                ss.clos.insert(cdst, ss.clos[csrc])\n            } else {\n                ss.clos.remove(cdst)\n            },",
    "            clos: ss.clos.insert(cdst, ss.clos[csrc]),")
