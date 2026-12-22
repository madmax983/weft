# DESC: the program of one task may call `sim.run` (`NoSpawn` with `True` for its `SimRun` part): the step of the call pushes a simulation, which the world of one task does not have.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Stack.lean"
s = p.read_text()
old = "d.intrinsic ≠ some .WithTimeout ∧ d.intrinsic ≠ some .SimRun"
assert s.count(old) == 1
p.write_text(s.replace(old, "d.intrinsic ≠ some .WithTimeout ∧ True"))
