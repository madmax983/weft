# DESC: Store variables spec: `spec_change_row` does not compare the node of the facts with the mirror node.
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_stores.rs"
sub(d,f,"""    &&& f < map.node_of@.len()
    &&& map.node_of@[f as int] == Some(n as usize)
    &&& m < rows.places@.len()""","""    &&& f < map.node_of@.len()
    &&& m < rows.places@.len()""")
