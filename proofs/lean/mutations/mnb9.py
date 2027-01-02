# DESC: a literal of Vec elements gets a wrong ghost tag (valTag of a Vec is vec int, stage NB): the tag does not match the shape of the elements, so valTag_of fails.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Sem/Machine.lean"
s = p.read_text()
old = '  | .vec _ (some e) => some (.vec e)'
assert s.count(old) == 1
p.write_text(s.replace(old, '  | .vec _ (some e) => some (.vec .int)'))
