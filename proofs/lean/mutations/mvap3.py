# DESC: `appendB` lets an element reference have a value at the call (`erefFree tys bd i` -> `true`): the store to the buffer of the receiver can then change the item under the reference, so `append_step` fails (stage AP).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '        !upvarL bd x && erefFree tys bd i &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '        !upvarL bd x && true &&\n'))
