# DESC: L5b model: `in_resolve_all` of `made_site.rs` does not stop at a captured capability.
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/effects/src/made_site.rs"
sub(d,f,"""        0 <= i < c.len() && #[trigger] c[i].adds.contains(e) && c[i].handler == Option::Some(h)
            && open_to(c, e, i)""","""        0 <= i < c.len() && #[trigger] c[i].adds.contains(e) && c[i].handler == Option::Some(h)""")
