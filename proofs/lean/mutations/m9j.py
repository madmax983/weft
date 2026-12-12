# DESC: a clause body can enter with a reference local that points to the continuation local.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '  freeOf (targets tys (noKont cb)) (entryI (noKont cb)) kl &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, ''))
