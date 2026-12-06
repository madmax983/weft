# DESC: the text of a duration is UB.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Sem/Machine.lean"
s = p.read_text()
old = '      | .dur ms => return if ms % 1000 == 0 then s!"{ms / 1000}s" else s!"{ms}ms"\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '      | .dur _ => ub "the text of a duration"\n'))
