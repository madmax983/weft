# DESC: `ownRvB` accepts `l = move x` of a linear owning local: the linear id of the value is not checked against the other cells (`linIdOf_valOk_notLin` in `ownRv_step`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/OwnAgg.lean"
s = p.read_text()
old = '      ownOf tys bd x == some k && k.notLin\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '      ownOf tys bd x == some k\n'))
