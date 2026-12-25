# DESC: a `join` that blocks does not give `s.cur < t` (the joined task may have a smaller id than the task that waits): the proof of no deadlock (`SchedN.live`, by the largest id that is not done) needs it (`sched_after_jwait`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Join.lean"
s = p.read_text()
for old, new in [
    ("    s' = jwaitState s t ∧ s.tasks[t]? = some x ∧ x.st ≠ .done ∧ s.cur < t ∧\n",
     "    s' = jwaitState s t ∧ s.tasks[t]? = some x ∧ x.st ≠ .done ∧ True ∧\n"),
    ("      exact .inr (.inl ⟨t, xr, h0', hnf, preMoveS_top hfr hb hpm' (noGuard_term hblk hst), rfl, hxr, hdn, hct, hac.noU⟩)\n",
     "      exact .inr (.inl ⟨t, xr, h0', hnf, preMoveS_top hfr hb hpm' (noGuard_term hblk hst), rfl, hxr, hdn, trivial, hac.noU⟩)\n"),
]:
    assert s.count(old) == 1, old
    s = s.replace(old, new)
p.write_text(s)
