# DESC: a cell value with no linear id may hold a struct with a linear id (`NoLinD`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/VTy.lean"
s = p.read_text()
old = '  | n + 1, .strct _ vs l => l = none ∧ ∀ x ∈ vs, NoLinD n x\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  | n + 1, .strct _ vs _ => ∀ x ∈ vs, NoLinD n x\n'))
