# DESC: L4 spec: a handle body can take more linear parameters than the handle moves (`v_handle_ok`).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_embed.rs"
sub(d,f,"""    &&& moves.len() == bs.lins.len()
    &&& moves.no_duplicates()
    &&& forall|j: int| 0 <= j < moves.len() ==> v_live""","""    &&& moves.no_duplicates()
    &&& forall|j: int| 0 <= j < moves.len() ==> v_live""")
