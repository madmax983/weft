# DESC: `ownRvB` does not check the shape of the type of a struct literal: the value is then not a value of the shape of the owning local (`ownRv_step`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/OwnAgg.lean"
s = p.read_text()
old = '    vtyOf tys 16 (.mk t []) == some (.strct a ks) && ownOpsB tys bd i ops.toList ks\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    ownOpsB tys bd i ops.toList ks\n'))
