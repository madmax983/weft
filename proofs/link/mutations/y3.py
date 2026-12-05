# DESC: L5b spec and exec: `made_site_core` does not intersect with the old destinations.
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_sites.rs"
sub(d,f,"""    &&& old.contains(h)
    &&& exists|k: int|""","""    &&& exists|k: int|""")
sub(d,f,"""            let keep = contains_u64(old, h);""","""            let keep = true;""")
sub(d,f,"""(before.contains(h) || (old@.contains(h) && exists|m: int|""","""(before.contains(h) || (exists|m: int|""")
sub(d,f,"""#[trigger] out@.contains(x) <==> (before.contains(x) || (old@.contains(x)
                && exists""","""#[trigger] out@.contains(x) <==> (before.contains(x) || (true
                && exists""")
sub(d,f,"""#[trigger] out@.contains(h) <==> (old@.contains(h) && exists|j: int|""","""#[trigger] out@.contains(h) <==> (true && exists|j: int|""", 2)
sub(d,f,"""#[trigger] before.contains(h) <==> (old@.contains(h) && exists|j: int|""","""#[trigger] before.contains(h) <==> (true && exists|j: int|""")
