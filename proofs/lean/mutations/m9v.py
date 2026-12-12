# DESC: a `perform` of `Fail` may have a handler in the program (`FailOk` has no check of the handlers): a clause of the program may take it.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Stack.lean"
s = p.read_text()
old = '    (∀ (hid : HandlerId) (hd : HandlerDecl), env.prog.handlers[hid]? = some hd → hd.effect ≠ e) ∧\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    True ∧\n'))
