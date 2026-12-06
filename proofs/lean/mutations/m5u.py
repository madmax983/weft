# DESC: the check accepts a `Mention` of a local with no cell.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Stmt.lean"
s = p.read_text()
old = '  | .Mention p => p.proj.isEmpty && c.has p.local\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  | .Mention p => p.proj.isEmpty\n'))
