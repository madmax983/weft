# DESC: `SliceC` lets the end of a slice go one past the buffer (`hi ≤ xs.length` -> `hi ≤ xs.length + 1`): then `par_item` can give a reference past the last item, so `item_step` fails (stage C2).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Inv.lean"
s = p.read_text()
old = '      hi ≤ xs.length ∧ ∀ y ∈ xs, ValOk e y\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '      hi ≤ xs.length + 1 ∧ ∀ y ∈ xs, ValOk e y\n'))
