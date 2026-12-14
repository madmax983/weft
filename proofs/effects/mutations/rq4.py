# DESC: a `resume` with `rups` passes up no effect to the rules (it ignores `rups`).
# EXPECT: 209 verified, 1 error
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/checker.rs", "        Some(r) => Seq::new(r.len(), |j: int| env[r[j] as int]),", "        Some(r) => Seq::empty(),")
