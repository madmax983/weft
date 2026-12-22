# DESC: an unwinding waits for the children of its scopes also when no child runs (`unwindStep`): no task can wake it, a deadlock (UB) (stage X2).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Sem/Machine.lean"
s = p.read_text()
old = '''    let kids ← notDone (← childrenIn fs)
    if !kids.isEmpty then
'''
assert s.count(old) == 1
p.write_text(s.replace(old, old.replace('if !kids.isEmpty', 'if true')))
