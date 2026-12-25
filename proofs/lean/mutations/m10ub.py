# DESC: a `spawn` of the fragment may move an upvar local (no `upvarL` in the check of `spawn`): the move would write a lent cell of the site (`kill_inv` needs `upvarL = false`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "      freeOf (targets tys bd) i x && !upvarL bd x\n  | .Assert _ _ _ =>"
assert s.count(old) == 1
p.write_text(s.replace(old, "      freeOf (targets tys bd) i x && true\n  | .Assert _ _ _ =>"))
