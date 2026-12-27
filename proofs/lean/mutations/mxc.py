# DESC: the check of a `spawn` does not ask for a data result of the child (`retAllB`): the unwinder of the parent could drop a result with a linear value (stage X2).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = ' (cb : Body) : Bool :=\n  (kindOf tys cb cb.ret).isSome\n'
assert s.count(old) == 1
p.write_text(s.replace(old, ' (cb : Body) : Bool :=\n  ((kindOf tys cb cb.ret).isSome || (kindOf tys cb cb.ret).isNone)\n'))
