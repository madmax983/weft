# DESC: a block can jump back to the entry block of a body.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Block.lean"
s = p.read_text()
old = '  (bd.blocks.toList.all fun blk => !blk.term.kind.succs.contains bd.entry) &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  (bd.blocks.toList.all fun _ => true) &&\n'))
