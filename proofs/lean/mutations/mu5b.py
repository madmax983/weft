# DESC: A call before the `resume` may give its value to a task handle (`tskOf .. = false` -> `True` in `CallFwd`, `!tskOf ..` -> `true` in `callFwdB`): the return of the callee into the clause frame then needs the facts of a task handle, so `fresh_call_return` fails (stage U5g.2).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Stack.lean"
s = p.read_text()
old = '    env.prog.fns[fn]? = some d ∧ d.body = some cbi ∧ PlainB env cbi ∧ b < n ∧ P n ∧\n    tskOf tys bd dest.local = false ∧ ¬ HasMulti env\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    env.prog.fns[fn]? = some d ∧ d.body = some cbi ∧ PlainB env cbi ∧ b < n ∧ P n ∧\n    True ∧ ¬ HasMulti env\n'))
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = 'plainBB env cbi && !tskOf tys cb dest.local && !hasMultiB env'
assert s.count(old) == 1
p.write_text(s.replace(old, 'plainBB env cbi && true && !hasMultiB env'))
