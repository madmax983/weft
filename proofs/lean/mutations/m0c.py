# DESC: the word scan finds an `axiom` declaration.
# EXPECT: forbidden words in the Lean sources
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Util/Assoc.lean"
s = p.read_text()
p.write_text(s.replace("namespace Assoc\n", "namespace Assoc\n\naxiom unused_extra : True\n", 1))
