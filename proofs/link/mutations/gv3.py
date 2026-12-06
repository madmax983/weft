# DESC: Glue validation spec: a walk of the mirror can go through a node that kills a mapped variable (`spec_walk` without `spec_quiet`; spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_refine.rs"
sub(d,f,""" && spec_quiet(
        b,
        r,
        x,
    ) && spec_walk(""",""" && spec_walk(""")
sub(d,f,"        if x >= nn || b.nodes[x].succs.is_empty() || !quiet(b, r, img, x) {","        if x >= nn || b.nodes[x].succs.is_empty() {")
