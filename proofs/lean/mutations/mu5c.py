# DESC: A call before the `resume` is accepted in a program with a `multi` operation (`¬ HasMulti env` -> `True` in `CallFwd`, `!hasMultiB env` -> `true` in `callFwdB`): the fresh record can then have more than one resume, so the entry into `FreshCall` fails (stage U5g.2).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Stack.lean"
s = p.read_text()
old = '    env.prog.fns[fn]? = some d ∧ d.body = some cbi ∧ PlainB env cbi ∧ b < n ∧ P n ∧\n    tskOf tys bd dest.local = false ∧ ¬ HasMulti env\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    env.prog.fns[fn]? = some d ∧ d.body = some cbi ∧ PlainB env cbi ∧ b < n ∧ P n ∧\n    tskOf tys bd dest.local = false ∧ True\n'))
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = 'plainBB env cbi && !tskOf tys cb dest.local && !hasMultiB env'
assert s.count(old) == 1
p.write_text(s.replace(old, 'plainBB env cbi && !tskOf tys cb dest.local && true'))
