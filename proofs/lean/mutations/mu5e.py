# DESC: The check of a clause of `RetAbort` accepts a call of `sleep` whose next block does not come after the block (`b < nn` -> `b ≤ nn` in `retTermSB`): the clause can loop while its continuation is fresh, and `SleepPre` does not hold (U5g.3 part B1).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '      !hasMultiB env && decide (b < nn) && sleepPreB env tys cb ia b blk\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '      !hasMultiB env && decide (b ≤ nn) && sleepPreB env tys cb ia b blk\n'))
