# DESC: `RestKeep` says that a step of an unwinding keeps each address that is not a cell (`TaskBuf s b` -> `¬ IsCell s b`): but the drop of a cell of the unwinding frees the buffers of that cell (stage C1, `dead_U`, `keep_endState_otB`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/UnwindInv.lean"
s = p.read_text()
old = "  ∀ b, TaskBuf s b → s'.heap[b]? = s.heap[b]?\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "  ∀ b, ¬ IsCell s b → s'.heap[b]? = s.heap[b]?\n"))
