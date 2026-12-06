# DESC: the init check does not check the reads of a terminator.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/IR/Init.lean"
s = p.read_text()
old = "  blk.stmts.toList.flatMap (fun s => s.kind.initOps) ++ blk.term.kind.initOps bd.ret\n"
assert old in s
p.write_text(s.replace(old, "  blk.stmts.toList.flatMap (fun s => s.kind.initOps)\n"))
