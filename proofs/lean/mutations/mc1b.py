# DESC: `OthersKept` says that a step keeps each address that is not a cell (`b ∈ bufsAt s.heap a` -> `¬ IsCell s b`): but a step of the running task writes and frees the buffers of its own cells (stage C1, `othersKept_of_footP`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Stack.lean"
s = p.read_text()
old = "      ∀ b ∈ bufsAt s.heap a, Keeps s s' b\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "      ∀ b, ¬ IsCell s b → Keeps s s' b\n"))
