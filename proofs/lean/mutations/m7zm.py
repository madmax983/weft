# DESC: the later arguments of a call may move a local that a capture cell of a function argument reads.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '      argsTypedB tys bd cb (prot ++ fnArgProt tys bd i o) (i.run o.initOps) os ls) ||\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '      argsTypedB tys bd cb prot (i.run o.initOps) os ls) ||\n'))
