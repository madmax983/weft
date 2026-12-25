# DESC: `Vec.new` gives no ghost tag: the shape of the elements is not known (stage E1).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Sem/Machine.lean"
s = p.read_text()
old = '  | "Vec.new" => let t ← destTag env dest; return .vec (← alloc (.list t [])) t\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  | "Vec.new" => let _ ← destTag env dest; return .vec (← alloc (.list none [])) none\n'))
