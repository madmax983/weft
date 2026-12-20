# DESC: `v_handle_ok`: the handler of a stop capability of the body can have clauses that are not inert (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_embed.rs"
sub(d,f,"    &&& v_is_stop(bs, a.env.len() as int) ==> forall|o: int| 0 <= o < clauses.len() ==> #[trigger] v_inert(p, clauses[o])\n","")
