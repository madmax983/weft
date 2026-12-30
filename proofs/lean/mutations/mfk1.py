# DESC: `forkB` accepts a `fork` whose branches give values of any shape (`ks.all (· == .unit)` -> a true test): but the fork mark gives the tuple of units to the destination, so the destination can get a value of the wrong shape (stage FK).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '  | some (.tuple ks) => ks.length == branches.size && ks.all (· == .unit) &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  | some (.tuple ks) => ks.length == branches.size && ks.all (fun _ => true) &&\n'))
