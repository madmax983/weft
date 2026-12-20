# DESC: kept slots: the unwinder releases a kept value at the handler of any capability of the frame.
# EXPECT: 225 verified, 3 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/model.rs"
sub(d, f, "    exists|j: int| #[trigger] is_stop(prog.blocks[f.block].sig, j) && j < f.env.len() && f.env[j] == h\n", "    exists|j: int| 0 <= j < f.env.len() && #[trigger] f.env[j] == h\n")
