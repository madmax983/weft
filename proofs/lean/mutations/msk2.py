# DESC: `capEnv` holds for each closure (`fieldCap` -> `true`): a `spawn` could take a closure with a kept or `ByRef` capture, whose cells are cells of the parent (`keptOk_capEnv`, `spawn_step`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/FnOf.lean"
s = p.read_text()
old = "  (List.range (envSize tys c)).all fun j => fieldCap (envField tys c j)\n"
assert s.count(old) == 1
s = s.replace(old, "  (List.range (envSize tys c)).all fun j => true\n")
p.write_text(s)
