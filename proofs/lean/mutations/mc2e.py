# DESC: `argsTypedB` lets an item reference go to a parameter that cannot hold one (`irefL tys cb l` -> `true`): the callee can then write through it or keep it past the fork, so `argsTypedB_sound` fails (stage C2).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '       pr.isEmpty && i.has r && irefL tys bd r && irefL tys cb l && (refKindOf tys bd r).isSome &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '       pr.isEmpty && i.has r && irefL tys bd r && true && (refKindOf tys bd r).isSome &&\n'))
