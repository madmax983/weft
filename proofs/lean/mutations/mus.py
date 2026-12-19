# DESC: the result of an `on abort` function may have a shape that is not flat (`LeafB`): the unwinding drops it, and the drop can free a buffer (`stack_onab_ret`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Unwind.lean"
s = p.read_text()
old = "  ∀ bd, env.prog.bodies[b]? = some bd → (kindOf env.tys bd bd.ret).isSome = true ∧\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "  ∀ bd, env.prog.bodies[b]? = some bd → True ∧\n"))
