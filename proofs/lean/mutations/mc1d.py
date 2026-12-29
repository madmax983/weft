# DESC: the buffers that a step keeps (`TaskBuf`) include the buffers of the cells of the running task (`taskFrames s` -> `s.frames ++ taskFrames s`): but a step of the running task writes and frees them (stage C1, `notTaskBuf_of_own`, `RestKeep`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Stack.lean"
s = p.read_text()
old = "  ∃ w ∈ taskFrames s, ∃ (l : LocalId) (a : Addr), w.cellOf l = some a ∧ b ∈ bufsAt s.heap a\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "  ∃ w ∈ s.frames ++ taskFrames s, ∃ (l : LocalId) (a : Addr), w.cellOf l = some a ∧ b ∈ bufsAt s.heap a\n"))
