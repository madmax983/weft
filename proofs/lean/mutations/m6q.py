# DESC: `r = &(*r').ps` does not ask that the part has the target shape of `r`.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/RefStmt.lean"
s = p.read_text()
old = '      | some js, some kx, some k => pathKind kx js == some k && (js.isEmpty || kx.uniq) &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '      | some js, some kx, some k => (js.isEmpty || kx.uniq) &&\n'))
