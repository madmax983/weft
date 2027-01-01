# DESC: `FreshW` drops `AllAbort` (`AllAbort env tys B` -> `True`): then the first step of the unwinding of a task that slept in a fresh clause has no abortable bodies, and `FreshW.unw` gives no `UnwTF0` (U5g.3 part A4).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/SleepFresh.lean"
s = p.read_text()
old = '    3 ≤ A.length ∧ SleepF env tys B ann { S with frames := A ++ rest } ∧ AllAbort env tys B ∧\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    3 ≤ A.length ∧ SleepF env tys B ann { S with frames := A ++ rest } ∧ True ∧\n'))
