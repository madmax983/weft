# DESC: With empty run queues the scheduler does not go to the next timer: a run where each task sleeps is a deadlock (UB). `schedRoundN` fails (the case of no ready task needs `advanceToNextTimer`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Sem/Machine.lean"
s = p.read_text()
old = '    if ← advanceToNextTimer then return false\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    if false then return false\n'))
