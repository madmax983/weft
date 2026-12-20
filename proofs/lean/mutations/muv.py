# DESC: the program check does not need the `on abort` functions in the fragment (`onAbsB`): the unwinder can push the frame of a body that is not of `B` (`stack_onab_push`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "    | some ob => bs.contains ob || !(match env.prog.bodies[ob]? with\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "    | some ob => true || !(match env.prog.bodies[ob]? with\n"))
