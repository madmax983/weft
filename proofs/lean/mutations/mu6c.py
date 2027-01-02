# DESC: `NoUpE` holds in a program with upvar locals (`True` for the `upvarL` fact, P6 part 2): a sleeping fresh clause can have frames with lent cells, so `FrameU.lent_nil` fails.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Stack.lean"
s = p.read_text()
old = "  ∀ (b : BodyId) (bd : Body), env.prog.bodies[b]? = some bd → ∀ l, upvarL bd l = false\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "  ∀ (b : BodyId) (bd : Body), env.prog.bodies[b]? = some bd → ∀ l, True\n"))
