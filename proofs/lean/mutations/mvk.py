# DESC: a `perform` of a standard effect with handlers needs no `RootKind` for its result (`isStd env e = true` alone in `ProgFrag.perform`, and the check drops `rootKindB`): when no handler on the stack takes it, the root handler can give a value of another kind (`stack_perform`, `RootD`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/Stack.lean"
s = p.read_text()
old = "(isStd env e = true ∧ RootKind d op vk)) ∧"
assert s.count(old) == 1
p.write_text(s.replace(old, "(isStd env e = true ∧ True)) ∧"))
p = root / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "(isStd env e && rootKindB d op vk)"
assert s.count(old) == 1
s = s.replace(old, "(isStd env e && true)")
old = "(isStd env e = true ∧ RootKind d op vk)) ∧"
assert s.count(old) == 2
s = s.replace(old, "(isStd env e = true ∧ True)) ∧")
old = "fun h => .inr (.inr ⟨h.1, rootKindB_sound h.2⟩)"
assert s.count(old) == 1
p.write_text(s.replace(old, "fun h => .inr (.inr ⟨h.1, trivial⟩)"))
