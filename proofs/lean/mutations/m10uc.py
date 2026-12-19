# DESC: `upSiteB` accepts a source local with a `kept` mark (no `!keptL bd x`): a kept cell may hold a mark, and the child frame reads it as a lent cell with no mark (`bind_inv` needs `kept = false`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "        !keptL bd x && !isEnvL bd x &&\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "        true && !isEnvL bd x &&\n"))
