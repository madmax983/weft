# DESC: a `ScopeWait` that blocks does not ask that a cancelled task is in a program where each body is `Abortable` (`wait_step`): `checkInterrupt` aborts the task (U4a).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Wait.lean"
s = p.read_text()
old = '(hca : t.cancel = true → AllAbort env tys B)'
assert s.count(old) == 1
p.write_text(s.replace(old, '(hca : t.cancel = true → True)'))
