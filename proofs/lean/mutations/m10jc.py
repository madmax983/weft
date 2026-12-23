# DESC: a task handle may name a task in no scope (`ChildT` and `ResT` with `x.scope = none` as a case): the result of such a task is not known to fit the handle shape, so `join_step` cannot read it (`ResFits`) and the joined record is not a child (`runInv_join`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1]) / "Weft/Safety"
for name, old, new in [
    ('Inv.lean',
     '  s.cur < t ∧ ∃ x : Weft.Sem.Task, s.tasks[t]? = some x ∧ x.scope ≠ none\n',
     '  s.cur < t ∧ ∃ x : Weft.Sem.Task, s.tasks[t]? = some x ∧ (x.scope ≠ none ∨ x.scope = none)\n'),
    ('Inv.lean',
     '    s.tasks[t]? = some x ∧ x.scope = some sid ∧ ',
     '    s.tasks[t]? = some x ∧ (x.scope = some sid ∨ x.scope = none) ∧ '),
    ('Inv.lean',
     "    hs'.trans hs1, h1,",
     "    by rw [hs']; exact hs1, h1,"),
]:
    p = root / name
    s = p.read_text()
    assert s.count(old) == 1, old
    p.write_text(s.replace(old, new))
