# DESC: a call can write its result to a `Vec` local that an iterator can point to: the store frees the buffer (stage E2).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Block.lean"
s = p.read_text()
old = '      | some d => itrFree tys bd (i0.run (stmtsInit blk blk.stmts.size)) d\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '      | some d => itrFree tys bd #[] d\n'))
