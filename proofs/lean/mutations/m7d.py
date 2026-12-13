# DESC: the program check does not compare the operands of a closure aggregate with the captures.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '    | some d => d.captures.size == ops.size && (d.captures.toList.zip ops.toList).all (fun p =>\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    | some d => (d.captures.toList.zip ops.toList).all (fun p =>\n'))
