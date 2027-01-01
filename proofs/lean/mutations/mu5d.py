# DESC: The next block of a call before the `resume` may be the block of the call (`b < n` -> `b ≤ n` in `CallFwd`): the clause frame then does not go forward in its pre region, so the `FreshCall` fact `f.block < pendNext f` fails (stage U5g.2).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Stack.lean"
s = p.read_text()
old = '    env.prog.fns[fn]? = some d ∧ d.body = some cbi ∧ PlainB env cbi ∧ b < n ∧ P n ∧\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    env.prog.fns[fn]? = some d ∧ d.body = some cbi ∧ PlainB env cbi ∧ b ≤ n ∧ P n ∧\n'))
