# DESC: model: the unwinder takes the newest value (the largest resource id), not the highest slot.
# EXPECT: 189 verified, 2 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/model.rs"
sub(d, f, "    m.contains_key(sl) && forall|sl2: Slot| #[trigger] m.contains_key(sl2) ==> sl2 <= sl\n", "    m.contains_key(sl) && forall|sl2: Slot| #[trigger] m.contains_key(sl2) ==> m[sl2] <= m[sl]\n")
