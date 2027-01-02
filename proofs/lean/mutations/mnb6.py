# DESC: a Vec argument can have heavy elements (ArgsTyped without e.flat, stage NB): the value moves out with no flat tags (MoveOut needs TagsFlat), so vecArg_safe fails.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Entry.lean"
s = p.read_text()
old = '        vecOf tys bd x = some e ∧ vecOf tys cb l = some e ∧ e.flat ∧'
assert s.count(old) == 1
p.write_text(s.replace(old, '        vecOf tys bd x = some e ∧ vecOf tys cb l = some e ∧ True ∧'))
