# DESC: `appendB` does not ask that no live reference can point to the moved `Vec` (`freeOf (targets tys bd) i x` -> `true`): then the receiver can point to the moved `Vec` itself, so its buffer is not a free buffer, and `append_step` fails (stage AP).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '        i.has x && freeOf (targets tys bd) i x && freeOf (targets tys bd) (i.run [.kill r]) x &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '        i.has x && true && freeOf (targets tys bd) (i.run [.kill r]) x &&\n'))
