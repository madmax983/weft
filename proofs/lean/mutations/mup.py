# DESC: the check of a clause of `fail` that takes the `fail` of a timeout does not ask `RetAbort` (`tmClauseB` without `retAbortB`): the clause could `resume` into the frames that the timeout unwound (U5e).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "        decide ((parsOf cbb).map (kindOf tys cbb) = [some VTy.str]) && retAbortB env tys bs cbb\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "        decide ((parsOf cbb).map (kindOf tys cbb) = [some VTy.str]) && true\n"))
