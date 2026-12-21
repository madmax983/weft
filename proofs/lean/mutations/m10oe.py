# DESC: `retB` accepts the result of a linear owning shape into an owning local with no check of its linear id (`k.notLin` gone): `stack_return` needs a value with no linear id for `store_own_inv`.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '    | some k => ownOf tys bd l == some k && k.notLin\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    | some k => ownOf tys bd l == some k\n'))
