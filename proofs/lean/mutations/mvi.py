# DESC: the check of a `perform` through a capability field reads the effect of field 0, not of field `j` (`capEff`): `capEff_sound` can not give `CapAt` with the effect of field `j`.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Block.lean"
s = p.read_text()
old = "      | [.Field j] => envCapB tys bd j\n      | _ => none\n    else none\n\n/-- The capability operand `cap` gives"
assert s.count(old) == 1
p.write_text(s.replace(old, "      | [.Field j] => envCapB tys bd 0\n      | _ => none\n    else none\n\n/-- The capability operand `cap` gives"))
