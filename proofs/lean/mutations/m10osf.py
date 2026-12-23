# DESC: a bounds check does not ask for an integer index (stage O6).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Stmt.lean"
s = p.read_text()
old = '    | _ => false) && opKind tys bd i o == some .int\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    | _ => false) && opKind tys bd i o == opKind tys bd i o\n'))
