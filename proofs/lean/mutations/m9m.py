# DESC: a `perform` may go through a field of a capability local (the check of the whole local is gone).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Block.lean"
s = p.read_text()
old = '    if px.isEmpty && i.has x then\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    if i.has x then\n'))
