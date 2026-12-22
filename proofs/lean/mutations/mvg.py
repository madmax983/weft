# DESC: the check of a call of `sim.run` does not check the closures of the body local (`simB` with `fun _ => true` for `tmoSrcB`): the body of the simulation may be out of the fragment.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "      ((fnSrcs tys bd).getD x []).all (tmoSrcB env tys bs bd dest.local)\n  | _ => false\n\ntheorem simB_sound"
assert s.count(old) == 1
p.write_text(s.replace(old, "      ((fnSrcs tys bd).getD x []).all (fun _ => true)\n  | _ => false\n\ntheorem simB_sound"))
