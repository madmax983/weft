# DESC: V3 check forgets that a cleanup block cannot end with a plain terminator.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/IR/Wf.lean"
s = p.read_text()
old = "  | .other => !blk.cleanup && i != bd.unwind_exit\n"
assert old in s
p.write_text(s.replace(old, "  | .other => i != bd.unwind_exit\n"))
