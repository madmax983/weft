# DESC: `r = &x.ps` with a non-empty path does not ask that the shape of `x` is unique.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/RefStmt.lean"
s = p.read_text()
old = '      | some js, some k0, some k => pathKind k0 js == some k && (js.isEmpty || k0.uniq) &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '      | some js, some k0, some k => pathKind k0 js == some k &&\n'))
