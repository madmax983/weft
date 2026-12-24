# DESC: the unwinder gives a task the worker after the outer worker at a `sim` mark (`unwindFrame`): the record of the task changes in an unwinding (stage X1).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Sem/Machine.lean"
s = p.read_text()
old = '''  | .sim _ outer =>
    let c := (← get).cur
    setTask c fun x => { x with simWorker := outer }
'''
assert s.count(old) == 1
p.write_text(s.replace(old, old.replace(':= outer', ':= outer + 1')))
