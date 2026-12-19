# DESC: the check of a clause body that returns with a fresh continuation takes any terminator of a block that is not a cleanup block (`retTermB`): a clause that does not return is not at a `Return` or at a root `perform`.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '  | .Perform _ _ _ _ n _ => rootTB env cb k && decide (b < n)\n  | _ => false\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  | .Perform _ _ _ _ n _ => rootTB env cb k && decide (b < n)\n  | _ => true\n'))
