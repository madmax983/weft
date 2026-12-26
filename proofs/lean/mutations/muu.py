# DESC: an aborting body can have a linear upvar local (no `upvarL` in `abortB`; retargeted in stage UL, where the check of a light body no longer looks at upvar locals): the unwinder would take the linear value out of a lent cell of the site (`abortB_sound`, `frameInv_U`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "        !upvarL bd l && (linAbB env tys bd l || tskOf tys bd l))"
assert s.count(old) == 1
p.write_text(s.replace(old, "        true && (linAbB env tys bd l || tskOf tys bd l))"))
