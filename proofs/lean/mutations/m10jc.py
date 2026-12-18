# DESC: a task handle may name a task in no scope (no `x.scope ≠ none` in `ResT`): the result of such a task is not known to fit the handle shape, so `join_step` cannot read it (`ResFits`) and the joined record is not a child (`runInv_join`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Inv.lean"
s = p.read_text()
for old, new in [
    ("  s.cur < t ∧ ∃ x : Weft.Sem.Task, s.tasks[t]? = some x ∧ x.scope ≠ none\n",
     "  s.cur < t ∧ ∃ x : Weft.Sem.Task, s.tasks[t]? = some x ∧ True\n"),
    ("  exact ⟨by rw [hsc.2.1]; exact hlt, x', hx', by rw [hs']; exact hs⟩\n",
     "  exact ⟨by rw [hsc.2.1]; exact hlt, x', hx', trivial⟩\n"),
]:
    assert s.count(old) == 1, old
    s = s.replace(old, new)
p.write_text(s)
