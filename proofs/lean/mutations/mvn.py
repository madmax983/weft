# DESC: the target of a `Goto` of a clause before its `resume` need not be in the set (`P b` for `P n` in `PreRes`, `R.contains b` in `preBlockB`): after the jump the clause frame can be at a block that does not lead to the `resume`, so `FreshInv` does not hold (`stack_fresh_fwd`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/Stack.lean"
s = p.read_text()
old = "((∃ n, blk.term.kind = .Goto n ∧ b < n ∧ P n) ∨"
assert s.count(old) == 1
p.write_text(s.replace(old, "((∃ n, blk.term.kind = .Goto n ∧ b < n ∧ P b) ∨"))
p = root / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "    | .Goto n => decide (b < n) && R.contains n"
assert s.count(old) == 1
p.write_text(s.replace(old, "    | .Goto n => decide (b < n) && R.contains b"))
