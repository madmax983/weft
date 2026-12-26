# DESC: B2+: the validator does not check that the captures of a `JoinClo` value are the captures of its parts, or cover them (`ir_embed.rs`, spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"""            &&& forall|k: int| 0 <= k < srcs@.len() ==> spec_is_clo(cl, #[trigger] srcs@[k])
            &&& spec_cap_sub(spec_caps(cl, dst), spec_cat_caps(cl, srcs@), spec_is_wide(wd, dst))""","""            &&& forall|k: int| 0 <= k < srcs@.len() ==> spec_is_clo(cl, #[trigger] srcs@[k])""")
sub(d,f,"""            let all = cat_caps(cl, srcs.as_slice());
            cap_sub(cap_list(cl, *dst), all.as_slice(), is_wide(wd, *dst))""","""            true""")
