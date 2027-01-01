# DESC: `MarkSep` does not say that the ids of the timeout marks of the stacks are less than `nextId`: then a new mark of the running task can have the id of a mark of another task, and the scheduler cannot show that the stacks keep distinct ids (U5b.2b).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Switch.lean"
s = p.read_text()
old = "  (∀ j x, TmIn x (StackOf s j ++ recsOf s j) → x < s.nextId) ∧\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "  True ∧\n"))
