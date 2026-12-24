# DESC: a store of an owning value does not ask that no iterator can point to the local (stage E2).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/OwnAgg.lean"
s = p.read_text()
old = 'ownRvB tys bd i rv k && itrFree tys bd (i.run rv.initOps) l\n'
assert s.count(old) == 1
p.write_text(s.replace(old, 'ownRvB tys bd i rv k && itrFree tys bd #[] l\n'))
