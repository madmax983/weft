# DESC: B1rc: a call takes the object away from handle `h` if the set of a mutable argument has the root group of `h` among other groups (`lemma_cell_fp`).
# EXPECT: 459 verified, 1 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/rc.rs",
    "        forall|g: Group| #[trigger] ms.vars[args[a].0].contains(g) ==> g == root_group(h),\n",
    "        ms.vars[args[a].0].contains(root_group(h)),\n")
