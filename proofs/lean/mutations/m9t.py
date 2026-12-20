# DESC: a `perform` of `Fail` aborts the task with no check of the bodies of the fragment (`FailOk` has no `Abortable`): a frame may hold a linear value that the unwinding drops.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Stack.lean"
s = p.read_text()
old = '    adtsInL tys ks = true ∧ ∀ b bd, B b → env.prog.bodies[b]? = some bd → Abortable env tys bd\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    adtsInL tys ks = true ∧ ∀ b bd, B b → env.prog.bodies[b]? = some bd → True\n'))
