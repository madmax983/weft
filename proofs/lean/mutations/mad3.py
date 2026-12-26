# DESC: `AtTask` does not have the call of `sim.clock.advance` (`AtAdvance env s` -> `False`): `stack_step` would get that call, but it changes the timers of other tasks (`stack_call`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/Stack.lean"
s = p.read_text()
old = "def AtTask (env : Env) (s : State) : Prop := AtSpawn env s ∨ AtJoin env s ∨ AtAdvance env s\n"
assert s.count(old) == 1
s = s.replace(old, "def AtTask (env : Env) (s : State) : Prop := AtSpawn env s ∨ AtJoin env s ∨ False\n")
p.write_text(s)
