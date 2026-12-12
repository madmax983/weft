# DESC: the Bool check of a light cleanup block takes any terminator (`lightBlockB`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/UnwindInv.lean"
s = p.read_text()
old = '    | _ => false)) &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    | _ => true)) &&\n'))
