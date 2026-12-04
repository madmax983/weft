# DESC: `spec_result_ok` does not compare the group of the destination with the group of the result.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"""    &&& d.root == ga.root
    &&& d.path@ == ga.path@ + path
}""","""    &&& d.root == ga.root
}""")
