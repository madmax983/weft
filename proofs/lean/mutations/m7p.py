# DESC: a closure aggregate whose captures are not all `Kept`.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '        | .Kept => true\n        | _ => false'
assert s.count(old) == 1
p.write_text(s.replace(old, '        | .Kept => true\n        | _ => true'))
