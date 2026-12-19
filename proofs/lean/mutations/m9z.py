# DESC: the end of the unwinding of a dropped continuation does not ask that a cancelled task is in a program where each body is `Abortable` (`unwD_end`): `checkInterrupt` aborts a cancelled task, and the frames are an unwinding only when each body is `Abortable` (U4a).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ClauseRet.lean"
s = p.read_text()
old = '    (ht : s.tasks[s.cur]? = some t) (hca : t.cancel = true → AllAbort env tys B)\n    (hex : s.expired = []) (hso : ScopesOk s) :\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    (ht : s.tasks[s.cur]? = some t) (hca : t.cancel = true → True)\n    (hex : s.expired = []) (hso : ScopesOk s) :\n'))
