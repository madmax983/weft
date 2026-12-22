# DESC: a handled body can have an upvar local whose source has no cell at the `handle`, or a value of another kind (`handleB` checks the site of the wrong body, step H1).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '          upSiteB tys bd cb i &&\n          resumesB'
assert s.count(old) == 1
p.write_text(s.replace(old, '          upSiteB tys bd bd i &&\n          resumesB'))
