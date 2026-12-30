# DESC: `ParKeep` drops the fact that a step of a parent at its `fork` mark keeps the heap below its size (`y < s.heap.size` -> `y < 0`): but then the parent can change the buffers under the item references of its children, so `othersHoldB_sw` fails (stage C2).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Switch.lean"
s = p.read_text()
old = "    ∀ y, y < s.heap.size → s'.heap[y]? = s.heap[y]?\n\n/-- Each task that does not run keeps its frames (stage C2)."
assert s.count(old) == 1
p.write_text(s.replace(old, "    ∀ y, y < 0 → s'.heap[y]? = s.heap[y]?\n\n/-- Each task that does not run keeps its frames (stage C2)."))
