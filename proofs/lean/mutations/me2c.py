# DESC: an iterator over elements of another shape than the shape of its local (stage E2).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ItrStmt.lean"
s = p.read_text()
old = "        | some (.vec e), some e' => decide (e = e')\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "        | some (.vec e), some e' => decide (e = e) && decide (e' = e')\n"))
