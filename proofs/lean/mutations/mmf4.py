# DESC: The `multi` case of `ProgFrag.perform` lets the effect be a standard effect (`isStd env e = isStd env e` for `isStd env e = false`): a `perform` that no handler takes goes to the root handler, which has no value of the result kind (`stack_perform`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/Stack.lean"
s = p.read_text()
old = "          (od.multi = true ∧ isStd env e = false ∧ MultiOk env tys ann e op vk)) ∧\n"
assert s.count(old) == 1
s = s.replace(old, "          (od.multi = true ∧ isStd env e = isStd env e ∧ MultiOk env tys ann e op vk)) ∧\n")
p.write_text(s)
p = root / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "          (od.multi = true ∧ isStd env e = false ∧ MultiOk env tys (anno env) e op vk)) ∧\n"
assert s.count(old) == 1
s = s.replace(old, "          (od.multi = true ∧ isStd env e = isStd env e ∧ MultiOk env tys (anno env) e op vk)) ∧\n")
old = "        (od.multi = true ∧ isStd env e = false ∧ MultiOk env tys (anno env) e op vk)) ∧\n"
assert s.count(old) == 1
s = s.replace(old, "        (od.multi = true ∧ isStd env e = isStd env e ∧ MultiOk env tys (anno env) e op vk)) ∧\n")
old = "        (od.multi && !isStd env e && multiOkB env tys e op vk)) &&\n"
assert s.count(old) == 1
s = s.replace(old, "        (od.multi && true && multiOkB env tys e op vk)) &&\n")
old = "      · exact .inr ⟨hmul, hstd, multiOkB_sound hmo⟩"
assert s.count(old) == 1
s = s.replace(old, "      · exact .inr ⟨hmul, rfl, multiOkB_sound hmo⟩")
p.write_text(s)
