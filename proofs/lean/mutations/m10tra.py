# DESC: a task handle result may go to a destination that is not a task handle local (no `tskOf tys bd l` in `retB`): the store of the handle at the `Return` would break the value of the local (`store_tsk_inv` in `stack_return`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
for rel, old, new in [
    ('Weft/Safety/ProgCheck.lean',
     '  (tskOf tys cb cb.ret && tskOf tys bd l && decide (tskShape tys cb cb.ret = tskShape tys bd l)) ||\n',
     '  (tskOf tys cb cb.ret && true && decide (tskShape tys cb cb.ret = tskShape tys bd l)) ||\n'),
    ('Weft/Safety/Stack.lean',
     '    (tskOf tys cb cb.ret = true ∧ tskOf tys bd l = true ∧ tskShape tys cb cb.ret = tskShape tys bd l) ∨\n',
     '    (tskOf tys cb cb.ret = true ∧ True ∧ tskShape tys cb cb.ret = tskShape tys bd l) ∨\n'),
    ('Weft/Safety/ProgCheck.lean',
     '    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1.1, h.1.2, h.2⟩)))\n',
     '    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1.1, trivial, h.2⟩)))\n'),
]:
    p = root / rel
    s = p.read_text()
    assert s.count(old) == 1, old
    p.write_text(s.replace(old, new))
