# DESC: a call of `with_timeout` can put a timeout mark with an old id (no `s.nextId ≤ id` in `markFrom_mark`): then the mark can have the id of a mark of another task, and a step of this task can take that id out of `expired` (U5b.2b).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Stack.lean"
s = p.read_text()
old = '    (hid : s.nextId ≤ id)\n'
assert s.count(old) == 1
p.write_text(s.replace(old, ''))
