# DESC: the third case of `QState` drops `FreshW` (`FreshW env tys B ann s` -> `True`): then a quantum round of that case has no facts of the stack of the task, and `quantumRoundN` has no proof (U5g.3, P6).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/RunQ.lean"
s = p.read_text()
old = '    (RunBase env tys B ann s ∧ FreshW env tys B ann s ∧ s.flow = .cont ∧ s.cur = c)'
assert s.count(old) == 1
p.write_text(s.replace(old, '    (RunBase env tys B ann s ∧ True ∧ s.flow = .cont ∧ s.cur = c)'))
