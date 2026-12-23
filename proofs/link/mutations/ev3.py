# DESC: Effects glue validation spec: a node that gives a live value a new value needs no `Acquire` of its slot (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""            &&& crate::flows::spec_rebound_at(f, v, n) || crate::flows_linear::spec_overwrite_at(f, v, n) ==> spec_acquire_kept(
                blk,
                at.first as int,
                at.len as int,
                s as nat,
            )
""","")
