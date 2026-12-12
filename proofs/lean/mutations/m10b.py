# DESC: `sleepB` takes an argument of kind `bool`: `durArg` faults on it, and the check does not imply `SleepCall` (`sleepB_sound`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '    | some [.dur] | some [.int] => true\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    | some [.dur] | some [.int] | some [.bool] => true\n'))
