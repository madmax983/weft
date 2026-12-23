# DESC: `NoTmFn` lets a program have a `with_timeout` function (`¬ IsTimeoutFn d` -> `True`): an expired timeout could fire after the value of a nested `resume` goes to its frame (`chain_noTm`, `stack_resume_nest`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/Stack.lean"
s = p.read_text()
old = "  ∀ (fn : FnId) (d : FnDecl), env.prog.fns[fn]? = some d → ¬ IsTimeoutFn d\n"
assert s.count(old) == 1
s = s.replace(old, "  ∀ (fn : FnId) (d : FnDecl), env.prog.fns[fn]? = some d → True\n")
p.write_text(s)
