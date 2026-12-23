# DESC: `NestW` lets the mark at the head of the parked frames of a nested record be a fresh record that is not nested (`r'.st ≠ .fresh` -> `r'.st = r'.st`): the resume of the top record could change it (`NestW.keepOn`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/Stack.lean"
s = p.read_text()
old = "      ∀ x, Q0.head? = some (.clause x) → x ∈ ids' ∨ ∃ r', s.conts[x]? = some r' ∧ r'.st ≠ .fresh"
assert s.count(old) == 1
s = s.replace(old, "      ∀ x, Q0.head? = some (.clause x) → x ∈ ids' ∨ ∃ r', s.conts[x]? = some r' ∧ r'.st = r'.st")
p.write_text(s)
