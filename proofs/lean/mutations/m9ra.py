# DESC: `RootKind` takes any operation of `Clock`, not only `now`: `Clock.sleep` blocks the task and the frame does not go on at its next block (`safe_rootOp_root`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Stack.lean"
s = p.read_text()
old = '  (d.name = "Log" ∧ k = .unit) ∨ (d.name = "Clock" ∧ (d.ops[op]?.map (·.name)) = some "now" ∧ k = .dur)\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  (d.name = "Log" ∧ k = .unit) ∨ (d.name = "Clock" ∧ k = .dur)\n'))
