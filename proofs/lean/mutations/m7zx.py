# DESC: the entry call moves an environment field that is already moved.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '    isEnvL bd x && !i.has x &&\n      (match px.toList with\n       | [.Field j] =>\n         (match envFieldB tys bd j with\n          | some (.vec e) => vecOf'
assert s.count(old) == 1
p.write_text(s.replace(old, '    isEnvL bd x &&\n      (match px.toList with\n       | [.Field j] =>\n         (match envFieldB tys bd j with\n          | some (.vec e) => vecOf'))
