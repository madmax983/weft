# DESC: a handler can have a clause body with an upvar local whose source has no cell at the `handle`, or a value of another kind (`clausesB` checks the site of the wrong body, step H2).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '    | some cbb => upSiteB tys bd cbb i\n    | none => false\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    | some _ => upSiteB tys bd bd i\n    | none => false\n'))
