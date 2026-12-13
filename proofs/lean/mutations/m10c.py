# DESC: `sleepB` does not check that the destination of `sleep` holds a unit: the value `()` of the wake goes into a local of another kind, and the check does not imply `SleepCall` (`sleepB_sound`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '    args.size == 1 && kindOf tys bd dest.local == some .unit && sleepEnvB env &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    args.size == 1 && sleepEnvB env &&\n'))
