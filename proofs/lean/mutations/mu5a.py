# DESC: A plain callee may jump back to its own block (`j < n` -> `j ≤ n` for `Goto`, in `PlainB` and in `plainBB`): the callee can loop, so its steps under `FreshCall` do not keep the order of blocks (stage U5g.2).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Stack.lean"
s = p.read_text()
old = '    (∃ n, blk.term.kind = .Goto n ∧ j < n) ∨\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    (∃ n, blk.term.kind = .Goto n ∧ j ≤ n) ∨\n'))
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '      | .Goto n => decide (j < n)\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '      | .Goto n => decide (j ≤ n)\n'))
