# DESC: a ByRef capture of a Vec field or a ByMove capture of a field that is not a Vec (the capture mode does not match the field).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '        | some cap => capMove cap.mode == fieldVec (envField tys c j) &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '        | some cap => true &&\n'))
