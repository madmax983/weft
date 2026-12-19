# DESC: a body that can abort may spawn a task (`abortB` without `noSpawnB`): a child task in a scope could see the abort of its parent (`spawn_step`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '  | some bd => lightBodyB bd && (List.range bd.locals.size).all (unwL tys bd) && noScopeB bd &&\n      noSpawnB bd && noTimeoutB env bd\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  | some bd => lightBodyB bd && (List.range bd.locals.size).all (unwL tys bd) && noScopeB bd &&\n      true && noTimeoutB env bd\n'))
