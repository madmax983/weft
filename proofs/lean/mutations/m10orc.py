# DESC: the targets of an argument that is a reference to a heavy shape are not protected: a later argument can move them (stage O4).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '    (match vrefArgOf tys bd cb i prot o l with\n     | some r => argsTypedB tys bd cb (prot ++ (targets tys bd).getD r []) (i.run o.initOps) os ls\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    (match vrefArgOf tys bd cb i prot o l with\n     | some _ => argsTypedB tys bd cb prot (i.run o.initOps) os ls\n'))
