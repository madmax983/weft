# DESC: a clause can call `sleep` in a program with upvar locals (no `upvarL` check in `noKidsEB`, stage UL): the frames that a timeout unwinds during the sleep can hold lent cells, and the pad step reorders them (`noKidsEB_sound`, `framesU_perm`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "    noScopeB bd && (List.range bd.locals.size).all fun l => !upvarL bd l\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "    noScopeB bd && (List.range bd.locals.size).all fun l => true\n"))
