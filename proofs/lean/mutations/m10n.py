# DESC: a `ScopeWait` may wait on a local that is not a scope capability.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Block.lean"
s = p.read_text()
old = '  | .ScopeWait ⟨x, px⟩ _ _ _ => px.isEmpty && i.has x && scpOf tys bd x\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  | .ScopeWait ⟨x, px⟩ _ _ _ => px.isEmpty && i.has x\n'))
