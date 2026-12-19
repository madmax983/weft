# DESC: the return local of a body can be an environment local.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Block.lean"
s = p.read_text()
old = '    | _ => true) &&\n  !isEnvL bd bd.ret && '
assert s.count(old) == 1
p.write_text(s.replace(old, '    | _ => true) &&\n  true && '))
