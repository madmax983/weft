# DESC: Glue validation spec: a node on a walk can kill a mapped variable that the target node of the facts does not kill (`spec_quiet` without the kill; spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_refine.rs"
sub(d,f,"""        ) ==> 0 <= q < f.nodes@.len() && f.nodes@[q].kill@.contains(v as usize)
            && !f.nodes@[q].uses@.contains(v as usize)""","""        ) ==> 0 <= q < f.nodes@.len() && !f.nodes@[q].uses@.contains(v as usize)""")
sub(d,f,"                if !holds_item(&d.kill, row[c]) || holds_item(&d.uses, row[c]) {","                if holds_item(&d.uses, row[c]) {")
sub(d,f,"""==> d.kill@.contains(
                    #[trigger] pre@[k@[a] as int]@[c],
                ) && !d.uses@.contains(pre@[k@[a] as int]@[c]),""","""==> !d.uses@.contains(
                    #[trigger] pre@[k@[a] as int]@[c],
                ),""")
sub(d,f,"d.kill@.contains(#[trigger] row@[c2]) && !d.uses@.contains(row@[c2]),","!d.uses@.contains(#[trigger] row@[c2]),")
sub(d,f,"""            ) implies 0 <= q < f.nodes@.len() && f.nodes@[q as int].kill@.contains(v as usize)
            && !f.nodes@[q as int].uses@.contains(v as usize) by {""","""            ) implies 0 <= q < f.nodes@.len() && !f.nodes@[q as int].uses@.contains(v as usize) by {""")
sub(d,f,"            assert(d.kill@.contains(pre@[k@[a] as int]@[c]));\n        }\n    }\n    true\n}\n\n/// A walk","            assert(!d.uses@.contains(pre@[k@[a] as int]@[c]));\n        }\n    }\n    true\n}\n\n/// A walk")
