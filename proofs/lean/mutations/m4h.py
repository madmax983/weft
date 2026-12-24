# DESC: T-USE takes each copy of a part as a move, with no `moved_at` of the copy.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Facts/FactsOf.lean"
s = p.read_text()
old = "  | .Assign _ (.Use (.Move q)) | .Consume q =>"
assert old in s
p.write_text(s.replace(old, "  | .Assign _ (.Use (.Move q)) | .Assign _ (.Use (.Copy q)) | .Consume q =>"))
