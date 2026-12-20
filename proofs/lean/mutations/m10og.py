# DESC: `vrefRvOk` accepts `r = &x.j` of a receiver that a closure keeps: a kept receiver must hold a reference with an empty path (`vref_assign_step` has no `keptL` fact for `VRefAt`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/VecMove.lean"
s = p.read_text()
old = '     | [.Field j], some k, some e => i.has x && !keptL bd r && pathKind k [j] == some (.vec e) &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '     | [.Field j], some k, some e => i.has x && pathKind k [j] == some (.vec e) &&\n'))
