# DESC: Effects glue validation spec: `spec_kept` does not look at the nodes before the found node (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""    forall|i: int| 0 <= i < j ==> !#[trigger] spec_removes(blk.nodes[first + i].instr, s)""","""    forall|i: int| 0 <= i < j && i < 0 ==> !#[trigger] spec_removes(blk.nodes[first + i].instr, s)""")
