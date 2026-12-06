# DESC: `Dead` frees the cell but the local keeps it (a dangling cell).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Sem/Machine.lean"
s = p.read_text()
old = "    free a\n    setCell l none\n  | _ => pure ()\n"
assert old in s
p.write_text(s.replace(old, "    free a\n  | _ => pure ()\n"))
