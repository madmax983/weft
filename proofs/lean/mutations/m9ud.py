# DESC: a clause that takes the `fail` of a timeout can have an upvar local (`TmH`): the proofs of `unwTH_end` need a clause frame with new cells only (step H2).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '        ((List.range cbb.locals.size).all fun l => !upvarL cbb l) && retAbortB'
assert s.count(old) == 1
p.write_text(s.replace(old, '        ((List.range cbb.locals.size).all fun _ => !upvarL cbb kl) && retAbortB'))
