# DESC: a literal of a linear struct does not ask that the operands have the shapes of the fields.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Linear.lean"
s = p.read_text()
old = '      if ops.toList.mapM (opKind tys bd i) = some ks then some (.lin a ks) else none\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '      if (ops.toList.mapM (opKind tys bd i)).isSome then some (.lin a ks) else none\n'))
