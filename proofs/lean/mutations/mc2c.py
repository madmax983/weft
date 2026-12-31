# DESC: `ForkTopP` counts an unwinding at a `fork` mark only after its first pass (`false` -> `true` in the `unw` case): but an interrupt of a parent gives an unwinding before its first pass, so the cells that the parent holds for its children are no longer held after the interrupt, and `parKeepAll_aborted` fails (stage C2).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Inv.lean"
s = p.read_text()
old = "      (ht : t ∈ ts) : ForkTopP t sid (.unwind (.fork sid ts h :: more) [] after false [] :: rest)\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "      (ht : t ∈ ts) : ForkTopP t sid (.unwind (.fork sid ts h :: more) [] after true [] :: rest)\n"))
