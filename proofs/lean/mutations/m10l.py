# DESC: a scope body need not be a body of the fragment.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '  | some sd => decide (dest.proj = #[]) && bs.contains sd.body &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  | some sd => decide (dest.proj = #[]) &&\n'))
