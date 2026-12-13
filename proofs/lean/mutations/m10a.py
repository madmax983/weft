# DESC: `sleepEnvB` does not check that no program handler takes `Clock`: `sleep` then performs to a program handler, not to the timer of the scheduler, and the check does not imply `SleepEnv` (`sleepEnvB_sound`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '''    | some d => isStd env e && d.name == "Clock" &&
        (d.ops.toList.findIdx? (·.name == "sleep")).isSome &&
        env.prog.handlers.toList.all (fun hd => hd.effect != e)
'''
assert s.count(old) == 1
p.write_text(s.replace(old, '''    | some d => isStd env e && d.name == "Clock" &&
        (d.ops.toList.findIdx? (·.name == "sleep")).isSome
'''))
