# DESC: L4 spec: a handle does not need the moved slots live with the flags of the body (`v_handle_ok`).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_embed.rs"
sub(d,f,"""    &&& forall|j: int| 0 <= j < moves.len() ==> v_live(a.lin, #[trigger] moves[j]) && a.lin[moves[j] as int] == Some(bs.lins[j])
""","")
