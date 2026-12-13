# DESC: the entry block of a body with a Vec field can run statements before the call.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '  | some blk => blk.stmts.size == 0 &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  | some blk =>\n'))
