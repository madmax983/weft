# DESC: `vrefRvOk` accepts `r = &x.ps` when `x` is not a target of `r`: a later move of `x` does not see the reference (stage O4).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/VecMove.lean"
s = p.read_text()
old = '      | some js, some k0, some k => heavyPath k0 js == some k &&\n          ((targets tys bd).getD r []).contains x\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '      | some js, some k0, some k => heavyPath k0 js == some k &&\n          ((targets tys bd).getD x []).contains x\n'))
