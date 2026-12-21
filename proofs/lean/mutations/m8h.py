# DESC: `Consume` of a linear local with no value (a second `Consume`) is in the fragment.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Stmt.lean"
s = p.read_text()
old = '  | .Consume p => p.proj.isEmpty && i.has p.local && (linOf tys bd p.local).isSome && !upvarL bd p.local\n'
assert s.count(old) == 1
p.write_text(s.replace(old,
  '  | .Consume p => p.proj.isEmpty && c.has p.local && (linOf tys bd p.local).isSome && !upvarL bd p.local\n'))
