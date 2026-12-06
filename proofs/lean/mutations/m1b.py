# DESC: the cell check of a block does not check its successors (the must annotation is not checked).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/IR/Wf.lean"
s = p.read_text()
old = """    bd.exitOk out blk.term.kind.exitClass &&
    blk.term.kind.succs.all (fun k => match ann[k]? with
      | some (some t) => Cells.subB t out
      | _ => false)"""
assert old in s
p.write_text(s.replace(old, "    bd.exitOk out blk.term.kind.exitClass"))
