# DESC: the check of an `on abort` function does not need a leaf body (`onAbGoodB`): the frame of the function could wait or perform above the unwinding (`OnAbGood`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "        cb.blocks.all (fun blk => onAbTB env cb blk.term.kind) &&\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "        true &&\n"))
