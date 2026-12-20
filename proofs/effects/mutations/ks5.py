# DESC: kept slots: a call that passes up any capability spares a value in a kept slot.
# EXPECT: 227 verified, 1 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/checker.rs"
sub(d, f, "prog.blocks[block].sig.caps, stops_only(sig, caps))", "prog.blocks[block].sig.caps, true)")
