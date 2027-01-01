# DESC: The check of a clause of `RetAbort` accepts a call of `sleep` in a program with a `multi` operation (no `!hasMultiB env` in `retTermSB`): a fresh clause frame of such a program must be of a body that never resumes by `RetT` (U5g.3 part B1).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '      !hasMultiB env && decide (b < nn) && sleepPreB env tys cb ia b blk\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '      true && decide (b < nn) && sleepPreB env tys cb ia b blk\n'))
