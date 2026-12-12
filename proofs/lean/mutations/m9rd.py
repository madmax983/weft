# DESC: `rootB` does not check that the effect is a standard effect: the root handler of an effect that is not a standard effect faults, and the check does not imply `RootOk` (`rootB_sound`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '    pd.isEmpty && isStd env e && env.prog.handlers.toList.all (fun hd => hd.effect != e) &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    pd.isEmpty && env.prog.handlers.toList.all (fun hd => hd.effect != e) &&\n'))
