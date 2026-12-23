# DESC: `r = &x.ps` for a receiver `r` does not ask that the part at `ps` has the target shape of `r`.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/VecMove.lean"
s = p.read_text()
old = '      | some js, some k0, some k => heavyPath k0 js == some k &&\n          ((targets tys bd).getD r []).contains x\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '      | some js, some k0, some k => heavyPath k0 js == heavyPath k0 js && k == k &&\n          ((targets tys bd).getD r []).contains x\n'))
