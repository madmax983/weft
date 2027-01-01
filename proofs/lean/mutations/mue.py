# DESC: a clause body that returns with a fresh continuation may have a return local that is not plain (`retAbortB` without `plainL` of the return local, `stack_clause_ret`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '  retTSB env tys cb ia && allAbortB env tys bs && plainL tys cb cb.ret\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  retTSB env tys cb ia && allAbortB env tys bs\n'))
