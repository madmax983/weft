# DESC: a bounds check or a length through a reference does not ask that each target has a value (stage O6).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Path.lean"
s = p.read_text()
old = '        if ((targets tys bd).getD p.local []).all i.has then projKind (.ty k0) rest else none\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '        if ((targets tys bd).getD p.local []).all (fun _ => i.has p.local) then projKind (.ty k0) rest else none\n'))
