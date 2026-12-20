# DESC: an `Assign` of the fragment may write an upvar local (no `upvarL` in `stmtFrag`): the cell of an upvar local can be a lent cell of the site, which the frame does not own (`assign_step` needs `upvarL = false`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Stmt.lean"
s = p.read_text()
old = "    (p.proj.isEmpty && c.has p.local && decide (p.local < i.size) && !upvarL bd p.local &&\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "    (p.proj.isEmpty && c.has p.local && decide (p.local < i.size) && true &&\n"))
