# DESC: `vrefRvOk` accepts `r = &x.j` of any field of an owning local: the field need not hold a `Vec` (`vref_assign_step` has no `VecPath` for the target).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/VecMove.lean"
s = p.read_text()
old = '     | [.Field j], some k, some e => i.has x && !keptL bd r && pathKind k [j] == some (.vec e) &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '     | [.Field j], some k, some e => i.has x && !keptL bd r && pathKind k [j] != none &&\n'))
