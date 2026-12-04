# DESC: Model: a call does not move the values into the callee (the callee slots stay empty).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/effects/src/model.rs"
sub(d,f,"        slots: seq_map(moved_vals(f.slots, moves)),\n", "        slots: Map::empty(),\n")
