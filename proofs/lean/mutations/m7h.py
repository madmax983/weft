# DESC: the annotations of the program check give a cell to the environment local of a closure body.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '  | some bd => (cellA bd, initA bd)\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  | some bd => (cellFix bd, initA bd)\n'))
