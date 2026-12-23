# DESC: `vrefRvOk` accepts a reborrow `r = &(*x).ps` when a target of `x` is not a target of `r` (stage O4).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/VecMove.lean"
s = p.read_text()
old = '      | some js, some k0, some k => heavyPath k0 js == some k &&\n          ((targets tys bd).getD x []).all (fun y => ((targets tys bd).getD r []).contains y)\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '      | some js, some k0, some k => heavyPath k0 js == some k &&\n          ((targets tys bd).getD x []).all (fun y => ((targets tys bd).getD x []).contains y)\n'))
