# DESC: `Dead x` does not ask that no reference with a value can point to `x`.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Stmt.lean"
s = p.read_text()
old = ('  | .Dead l => !bd.foreign l && c.has l && decide (l < i.size) &&\n'
       '    freeOfR (targets tys bd) (fun r => (vrefOf tys bd r).isSome) i l\n')
assert s.count(old) == 1
p.write_text(s.replace(old, '  | .Dead l => !bd.foreign l && c.has l && decide (l < i.size)\n'))
