# DESC: the frame that made the clauses of a mark is not below the mark (`ClausesOk`): the lent cells of a clause body then belong to no frame of the stack (step H2).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Handle.lean"
s = p.read_text()
old = '    ∃ w ∈ bl, ∀ (x : LocalId) (a : Addr), g0.cells[x]? = some (some a) → w.cellOf x = some a\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    ∃ w : SFrame, w = w ∧ ∀ (x : LocalId) (a : Addr), g0.cells[x]? = some (some a) → w.cellOf x = some a\n'))
