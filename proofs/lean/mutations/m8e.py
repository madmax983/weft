# DESC: an owning argument can be a local that a reference with a value points to.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '''       px.isEmpty && i.has x && !prot.contains x && freeOf (targets tys bd) i x &&
         !upvarL bd x &&
         (match ownOf tys bd x with'''
assert s.count(old) == 1
p.write_text(s.replace(old, '''       px.isEmpty && i.has x && !prot.contains x &&
         !upvarL bd x &&
         (match ownOf tys bd x with'''))
