# DESC: the text of the argument of a `perform` of `Fail` is not checked (`FailOk` has no `adtsInL`): `showVal` may read a value whose type is not in the table.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Stack.lean"
s = p.read_text()
old = '    adtsInL tys ks = true ∧ ∀ b bd, B b → env.prog.bodies[b]? = some bd → Abortable env tys bd\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    True ∧ ∀ b bd, B b → env.prog.bodies[b]? = some bd → Abortable env tys bd\n'))
