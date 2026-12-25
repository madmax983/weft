# DESC: a read `v[i]` does not ask that the checked index is `i`: another local was checked (stage E1).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Index.lean"
s = p.read_text()
old = '    if G.any (fun g => g.1.local == p.local && decide (g.1.proj.toList = pre) && g.2 == j) then\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    if G.any (fun g => g.1.local == p.local && decide (g.1.proj.toList = pre) && g.2 == g.2) then\n'))
