# DESC: `capEnv` does not look at the last field of the environment (`envSize tys c` -> `envSize tys c - 1`): the last capture of a spawned closure could be a cell of the parent task (`capEnv_at`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/FnOf.lean"
s = p.read_text()
old = "  (List.range (envSize tys c)).all fun j => fieldCap (envField tys c j)\n"
assert s.count(old) == 1
s = s.replace(old, "  (List.range (envSize tys c - 1)).all fun j => fieldCap (envField tys c j)\n")
p.write_text(s)
