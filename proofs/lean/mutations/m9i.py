# DESC: a `perform` of a `multi` operation is in the fragment as a `once` operation, with no `MultiOk` (`od.multi = od.multi` for `od.multi = false` in the `once` case): its record is a `multi` record with no `FreshMulti` facts (`stack_perform`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/Stack.lean"
s = p.read_text()
old = '        ((od.multi = false ∧\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '        ((od.multi = od.multi ∧\n'))
p = root / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '      ((!od.multi && (!isStd env e || failRootB env tys bs e d ks || (isStd env e && rootKindB d op vk))) ||\n'
assert s.count(old) == 1
s = s.replace(old, '      (((!isStd env e || failRootB env tys bs e d ks || (isStd env e && rootKindB d op vk))) ||\n')
old = '        ((od.multi = false ∧\n'
assert s.count(old) == 1
s = s.replace(old, '        ((od.multi = od.multi ∧\n')
old = '      ((od.multi = false ∧\n'
assert s.count(old) == 1
s = s.replace(old, '      ((od.multi = od.multi ∧\n')
old = '    · rcases hk with ⟨hmul, hstd⟩ | ⟨⟨hmul, hstd⟩, hmo⟩\n      · exact .inl ⟨hmul, hstd.elim'
assert s.count(old) == 1
s = s.replace(old, '    · rcases hk with hstd | ⟨⟨hmul, hstd⟩, hmo⟩\n      · exact .inl ⟨rfl, hstd.elim')
p.write_text(s)
