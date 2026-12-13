# DESC: a move of a local does not ask that no reference with a value can point to it.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/RvMove.lean"
s = p.read_text()
old = '    if p.proj.isEmpty && i.has p.local && freeOf (targets tys bd) i p.local && !keptL bd p.local then\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    if p.proj.isEmpty && i.has p.local && !keptL bd p.local then\n'))
