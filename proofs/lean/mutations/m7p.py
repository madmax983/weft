# DESC: a closure aggregate with a capture mode that the operand does not fit.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '        | .ByMove, .Move q => q.proj.isEmpty\n        | _, _ => false) &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '        | .ByMove, .Move q => q.proj.isEmpty\n        | _, _ => true) &&\n'))
