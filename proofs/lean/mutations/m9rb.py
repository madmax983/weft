# DESC: `RootOk` does not ask that no handler of the program takes the effect: a handler on the stack can take the operation, and the root handler does not run (`findH_noHandler`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Stack.lean"
s = p.read_text()
old = '  isStd env e = true ∧\n    (∀ (hid : HandlerId) (hd : HandlerDecl), env.prog.handlers[hid]? = some hd → hd.effect ≠ e) ∧\n    ∃ l k, dest = ⟨l, #[]⟩ ∧ kindOf tys bd l = some k ∧ RootKind d op k\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  isStd env e = true ∧ True ∧\n    ∃ l k, dest = ⟨l, #[]⟩ ∧ kindOf tys bd l = some k ∧ RootKind d op k\n'))
