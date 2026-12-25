# DESC: a checked index stays checked after a statement that is not a bounds check: the statement can change the index (stage E1).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/IxStmt.lean"
s = p.read_text()
old = '    | some ⟨.Bounds p (.Copy ⟨j, ⟨[]⟩⟩)⟩ => (elemsPlace p, j) :: guardsTo blk n\n    | _ => []\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    | some ⟨.Bounds p (.Copy ⟨j, ⟨[]⟩⟩)⟩ => (elemsPlace p, j) :: guardsTo blk n\n    | _ => guardsTo blk n\n'))
