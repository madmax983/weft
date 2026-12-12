# DESC: a call outside the entry block can move a Vec field of the environment.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '              ent && entryArgsB'
assert s.count(old) == 1
p.write_text(s.replace(old, '              entryArgsB'))
