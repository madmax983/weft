# DESC: a move of a local that a closure aggregate of the body captures.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/RvMove.lean"
s = p.read_text()
old = '    if p.proj.isEmpty && i.has p.local && freeOf (targets tys bd) i p.local && !keptL bd p.local then\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    if p.proj.isEmpty && i.has p.local && freeOf (targets tys bd) i p.local then\n'))
