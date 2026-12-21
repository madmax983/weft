# DESC: `ownOpB` does not check `freeOf` for a move into a part of an owning literal: a reference to the moved local stays and points to a cell that holds `.moved` (`move_vec_inv`, `move_own_inv` need it).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/OwnAgg.lean"
s = p.read_text()
old = '     px.isEmpty && i.has x && freeOf (targets tys bd) i x && !upvarL bd x &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '     px.isEmpty && i.has x && !upvarL bd x &&\n'))
