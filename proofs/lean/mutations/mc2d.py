# DESC: `IRefArg` drops the fact that the cell of the parent is held at its `fork` mark (`ForkHeld s b` -> `True`): but the callee frame needs that fact for the item reference in its parameter, so `entry_inv` fails (stage C2).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Entry.lean"
s = p.read_text()
old = '    s.heap[buf]? = some (some (.list (some k) xs)) ∧ xs[j]? = some y ∧ ValOk k y ∧ ForkHeld s b\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    s.heap[buf]? = some (some (.list (some k) xs)) ∧ xs[j]? = some y ∧ ValOk k y ∧ True\n'))
