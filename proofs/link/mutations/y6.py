# DESC: L5b spec and exec: `pass_ops` passes each operation on, also one that a local clause serves.
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_sites.rs"
sub(d,f,"""    !handled || serve[j] == SERVED_CALLER
}""","""    true
}""")
sub(d,f,"""        if !handled || serve[i] == SERVED_CALLER {
            out.push(sub[i]);""","""        if true {
            out.push(sub[i]);""")
