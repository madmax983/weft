# DESC: a task handle result may go to a task handle local of another task shape (no shape equality in `retB` and `RetOk`): the handle in the local could name a task whose result has another shape (stage SR, `stack_return`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
for rel, old, new in [
    ("Weft/Safety/ProgCheck.lean",
     "  (tskOf tys cb cb.ret && tskOf tys bd l && decide (tskShape tys cb cb.ret = tskShape tys bd l)) ||\n",
     "  (tskOf tys cb cb.ret && tskOf tys bd l && true) ||\n"),
    ("Weft/Safety/Stack.lean",
     "    (tskOf tys cb cb.ret = true ∧ tskOf tys bd l = true ∧ tskShape tys cb cb.ret = tskShape tys bd l) ∨\n",
     "    (tskOf tys cb cb.ret = true ∧ tskOf tys bd l = true ∧ True) ∨\n"),
    ("Weft/Safety/ProgCheck.lean",
     "  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h\n    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1.1, h.1.2, h.2⟩)))\n",
     "  · simp only [Bool.and_eq_true] at h\n    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1.1, h.1.2, trivial⟩)))\n"),
]:
    p = root / rel
    s = p.read_text()
    assert s.count(old) == 1, old
    p.write_text(s.replace(old, new))
