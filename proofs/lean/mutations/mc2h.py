# DESC: `itemB` lets the result of `par_item` go to a local that cannot hold an item reference (`irefL tys bd dest.local` -> `true`): the frame invariant then has no fact for that reference, so `itemB_sound` fails (stage C2).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '         | none => false) && irefL tys bd dest.local\n    | _ => false\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '         | none => false) && true\n    | _ => false\n'))
