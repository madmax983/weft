# DESC: a receiver can refer to a Vec with elements of any shape (VTy.heavy without elemH, stage NB): the decision of VTy.heavy and vref_target then fail.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Targets.lean"
s = p.read_text()
old = '(∃ e, k = .vec e ∧ e.elemH) ∨'
assert s.count(old) == 1
p.write_text(s.replace(old, '(∃ e, k = .vec e ∧ True) ∨'))
