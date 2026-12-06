# DESC: a reference argument does not ask that the parameter has the target shape of the reference.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '  | .Copy ⟨r, p⟩ => p.isEmpty && i.has r && (refKindOf tys bd r).isSome &&\n      refKindOf tys bd r == refKindOf tys cb l\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  | .Copy ⟨r, p⟩ => p.isEmpty && i.has r && (refKindOf tys bd r).isSome &&\n      (refKindOf tys cb l).isSome\n'))
