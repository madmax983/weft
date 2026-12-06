# DESC: an operator on two integers is UB when the second is zero (not a fault).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Sem/Machine.lean"
s = p.read_text()
old = '    | .Div => if y == 0 then fault "division by zero" else checkInt t (x.tdiv y)\n'
assert old in s
p.write_text(s.replace(old, '    | .Div => if y == 0 then ub "division by zero" else checkInt t (x.tdiv y)\n'))
