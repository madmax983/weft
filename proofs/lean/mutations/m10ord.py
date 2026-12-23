# DESC: a read through a reference to a heavy shape does not ask that each target has a value (stage O4).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Rv.lean"
s = p.read_text()
old = '            if ((targets tys bd).getD p.local []).all i.has then\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '            if ((targets tys bd).getD p.local []).all (fun _ => i.has p.local) then\n'))
