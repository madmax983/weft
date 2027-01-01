# DESC: `KidsIn` drops the owner of a scope mark (`sc.owner = s.cur` -> `True`): then `childrenIn` of the unwinding of `FreshW` can find a task that is no child of a scope of the running task, and `wait_childrenF` can not block the task (U5g.3, P6).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/LateFresh.lean"
s = p.read_text()
old = '  NoKids s w ∨ (∃ sid sc, w = .scope sid ∧ s.scopes[sid]? = some sc ∧ sc.owner = s.cur) ∨\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  NoKids s w ∨ (∃ sid sc, w = .scope sid ∧ s.scopes[sid]? = some sc ∧ True) ∨\n'))
