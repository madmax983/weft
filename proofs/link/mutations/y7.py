# DESC: L5b spec and exec: `kept_clauses` keeps the clauses whose operation is not in the walk set.
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_sites.rs"
sub(d,f,"""    !known || w.contains(o)
}""","""    !known || !w.contains(o)
}""")
sub(d,f,"""        let k = !known || contains_u32(w, ops[i]);""","""        let k = !known || !contains_u32(w, ops[i]);""")
