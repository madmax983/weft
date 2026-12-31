# DESC: An item reference argument does not protect its local (`prot ++ [r]` -> `prot`, in `ArgsTyped` and in `argsTypedB`): a later argument can then move the local, so the facts of the reference after the last argument fail (`ArgsTyped.has`, stage C2).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Entry.lean"
s = p.read_text()
old = '        ArgsTyped tys bd cb (prot ++ [r]) (i.run o.initOps) os ls)\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '        ArgsTyped tys bd cb prot (i.run o.initOps) os ls)\n'))
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '         argsTypedB tys bd cb (prot ++ [r]) (i.run o.initOps) os ls\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '         argsTypedB tys bd cb prot (i.run o.initOps) os ls\n'))
