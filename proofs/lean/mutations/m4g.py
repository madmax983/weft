# DESC: `missing` keeps only the requirements that the facts meet.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Facts/FactsOf.lean"
s = p.read_text()
old = "  (required tys prog fr).filter fun r => !r.any mem\n"
assert old in s
p.write_text(s.replace(old, "  (required tys prog fr).filter fun r => r.any mem\n"))
