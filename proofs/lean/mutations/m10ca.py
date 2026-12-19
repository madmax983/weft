# DESC: a step at a call of `sleep` does not ask that a cancelled task is in a program where each body is `Abortable` (`sleep_step`): `checkInterrupt` aborts the task (U4a).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Sleep.lean"
s = p.read_text()
old = "    (t : Weft.Sem.Task) (ht : s.tasks[s.cur]? = some t) (hca : t.cancel = true → AllAbort env tys B)\n    (hex : s.expired = []) (hso : ScopesOk s) (hO : Others s) :\n    Safe (step env) s fun _ s' => (∃ W ms,"
assert s.count(old) == 1
p.write_text(s.replace(old, "    (t : Weft.Sem.Task) (ht : s.tasks[s.cur]? = some t) (hca : t.cancel = true → True)\n    (hex : s.expired = []) (hso : ScopesOk s) (hO : Others s) :\n    Safe (step env) s fun _ s' => (∃ W ms,"))
