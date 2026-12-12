# DESC: the arguments of a call go to the list of parameters with the environment local in it.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Entry.lean"
s = p.read_text()
old = '  ((parsOf cb).zip args).foldl'
assert s.count(old) == 1
p.write_text(s.replace(old, '  (cb.params.toList.zip args).foldl'))
