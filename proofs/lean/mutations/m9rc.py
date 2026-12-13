# DESC: `rootKindB` gives a unit to the destination of any standard effect: the check does not imply `RootKind` (`rootKindB_sound`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '  | .unit => d.name == "Log"\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  | .unit => true\n'))
