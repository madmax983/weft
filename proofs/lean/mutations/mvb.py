# DESC: a root `perform` of a clause body with a fresh continuation may go back to its own block (`RootFwd` with `b ≤ n`, and the same in `retTermB`): the `goto` at the end of the quantum could then preempt the task, and no task state holds a fresh continuation (`stack_fresh_root`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Stack.lean"
s = p.read_text()
old = "  RootT env bd k ∧ ∀ cap op args dest n u, k = .Perform cap op args dest n u → b < n\n"
assert s.count(old) == 1
s = s.replace(old, "  RootT env bd k ∧ ∀ cap op args dest n u, k = .Perform cap op args dest n u → b ≤ n\n")
p.write_text(s)
q = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
t = q.read_text()
old2 = "  | .Perform _ _ _ _ n _ => rootTB env cb k && decide (b < n)\n"
assert t.count(old2) == 1
t = t.replace(old2, "  | .Perform _ _ _ _ n _ => rootTB env cb k && decide (b ≤ n)\n")
q.write_text(t)
