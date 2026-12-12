# DESC: the protected locals of a function argument leave out the kept locals.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Entry.lean"
s = p.read_text()
old = '  (targets tys bd).getD x [] ++\n    ((List.range i.size).filter (keptL bd)).flatMap fun y => y :: (targets tys bd).getD y []\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  (targets tys bd).getD x [] ++\n    ((List.range i.size).filter (keptL bd)).flatMap fun y => (targets tys bd).getD y []\n'))
