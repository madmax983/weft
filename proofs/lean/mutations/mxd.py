# DESC: the invariant of a task record does not say that only a child has an aborted handle (`TaskOkN`): the task at the end of an aborted handle could be in no scope, and its result could have a linear value (stage X3).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Sched.lean"
s = p.read_text()
old = '  (t.handle = .aborted → t.scope ≠ none) ∧'
assert s.count(old) == 1
p.write_text(s.replace(old, '  (t.handle = .aborted → t.scope ≠ none ∨ t.scope = none) ∧'))
s = p.read_text()
old = '⟨fun _ => hxs, hok\'.2⟩'
assert s.count(old) == 1
p.write_text(s.replace(old, '⟨fun _ => .inl hxs, hok\'.2⟩'))
