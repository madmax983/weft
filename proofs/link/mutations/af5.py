# DESC: Effects glue validation, tokens: a `once` token at a `multi` node need not have a copy point (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""        &&& crate::flows_multi::spec_once_var(f, v) && crate::flows_multi::spec_multi_at(f, n)
            && !crate::flows::spec_spared_at(f, v, n) ==> spec_copy_at(
            p,
            blk,
            at.first as int,
            at.len as int,
            s as nat,
            spec_tok_mid(f, v, n),
        )
""","")
sub(d,f,"""                if once && mm[n] && !sp && !find_copy(p, b, first, len, s, lout && !moved && !ma && !rb) {
                    return false;
                }
""","")
