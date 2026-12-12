# DESC: a `resume` in a clause body can give a value that does not fit the result of the handled body.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '      | .Resume _ _ dest _ _ => decide (dest.proj = #[]) && retB tys cb cbb dest.local &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '      | .Resume _ _ dest _ _ => decide (dest.proj = #[]) &&\n'))
