# DESC: the entry block of a clause body need not end with a `resume` of an argument of the shape of the result, or with a `Return` (M9 step D part 4).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '        decide ((parsOf cbb).map (kindOf tys cbb) = ks.map some) &&\n        (resumeAtB tys cbb (initA cbb) vk || retAbortB env tys bs cbb)\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '        decide ((parsOf cbb).map (kindOf tys cbb) = ks.map some)\n'))
