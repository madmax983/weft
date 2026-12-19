# DESC: a task handle result may go to a destination that is not a task handle local (no `tskOf tys bd l` in `retB`): the store of the handle at the `Return` would break the value of the local (`store_tsk_inv` in `stack_return`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
for rel, old, new in [
    ('Weft/Safety/ProgCheck.lean',
     '  (tskOf tys cb cb.ret && tskOf tys bd l) ||\n',
     '  (tskOf tys cb cb.ret && true) ||\n'),
    ('Weft/Safety/Stack.lean',
     '    (tskOf tys cb cb.ret = true ∧ tskOf tys bd l = true) ∨\n',
     '    (tskOf tys cb cb.ret = true ∧ True) ∨\n'),
    ('Weft/Safety/ProgCheck.lean',
     '    exact Or.inr (Or.inr (Or.inr (Or.inl h)))\n',
     '    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, trivial⟩)))\n'),
]:
    p = root / rel
    s = p.read_text()
    assert s.count(old) == 1, old
    p.write_text(s.replace(old, new))
