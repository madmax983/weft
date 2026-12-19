# DESC: `upSiteB` accepts an environment local as a source: an environment local has a view, not a cell, and `bindsFor` binds the upvar local to the view (`SiteOk` needs no view).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "        !keptL bd x && !isEnvL bd x &&\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "        !keptL bd x && true &&\n"))
