# DESC: `retB` accepts an owning result into a local of any shape: the store of the result then breaks the value of the local (`store_own_inv` in `stack_return`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '    | some k => ownOf tys bd l == some k && k.notLin\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    | some k => k.notLin\n'))
