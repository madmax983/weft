# DESC: a `Goto` of a clause before its `resume` can go back (`n = n` for `b < n` in `PreRes` and in `preBlockB`): a step on a back edge can end the quantum while the continuation is fresh, and the scheduler has no case for that (`jump_at`, `stack_fresh_fwd`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/Stack.lean"
s = p.read_text()
old = "((∃ n, blk.term.kind = .Goto n ∧ b < n ∧ P n) ∨"
assert s.count(old) == 1
p.write_text(s.replace(old, "((∃ n, blk.term.kind = .Goto n ∧ n = n ∧ P n) ∨"))
p = root / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "    | .Goto n => decide (b < n) && R.contains n"
assert s.count(old) == 1
s = s.replace(old, "    | .Goto n => decide (n = n) && R.contains n")
old = "exact .inl ⟨n, hk, h1.1, h1.2⟩"
assert s.count(old) == 1
p.write_text(s.replace(old, "exact .inl ⟨n, hk, rfl, h1.2⟩"))
