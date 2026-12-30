# DESC: `forkFrag` accepts two branches that move the same local (the test `Nodup` -> a true test): but the second move then reads a cell that the first move emptied (stage FK).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Block.lean"
s = p.read_text()
old = '    decide (branches.toList.filterMap forkLocal).Nodup\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    decide ((branches.toList.filterMap forkLocal).length = (branches.toList.filterMap forkLocal).length)\n'))
