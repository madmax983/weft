# DESC: `FreshAfter` drops `EndR` from the cancel case (`EndR r` -> `True`): then the unwinding can end the task with an `ok` result that no frame gave, and `FreshW.unw` gives no `UnwF` (U5g.3 part A4).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/SleepFresh.lean"
s = p.read_text()
old = '  (∃ r, af = .finish r ∧ EndR r ∧ rest = []) ∨\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  (∃ r, af = .finish r ∧ True ∧ rest = []) ∨\n'))
