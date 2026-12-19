# DESC: a `perform` of `Fail` in a program with handlers of `Fail` needs no `Abortable` bodies (`failRootB` without `abortB`): with no handler on the stack the task aborts with frames that are not frames of an unwinding.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '  isStd env e && d.name == "Fail" && adtsInL tys ks && bs.all (abortB env tys)\n\ntheorem failRootB_sound'
assert s.count(old) == 1
p.write_text(s.replace(old, '  isStd env e && d.name == "Fail" && adtsInL tys ks\n\ntheorem failRootB_sound'))
