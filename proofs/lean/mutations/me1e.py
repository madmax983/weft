# DESC: the terminator of a block has checked indexes: a task can wait there, and another task can change the heap (stage E1).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/IxStmt.lean"
s = p.read_text()
old = '  if n < blk.stmts.size then guardsTo blk n else []\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  if n ≤ blk.stmts.size then guardsTo blk n else []\n'))
