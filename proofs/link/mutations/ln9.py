# DESC: Effects glue validation, linear values: the copy rule of a linear `once` value looks only at `live_out`, not at a reference or a call argument (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""        && !crate::flows::spec_spared_at(f, v, n) && spec_held(f, v, n) ==> spec_copy_at(""","""        && !crate::flows::spec_spared_at(f, v, n) && crate::flows_multi::spec_live_out(f, v, n) ==> spec_copy_at(""")
sub(d,f,"""                if (lout || has_pair(lam, v, n)) && !find_copy(p, b, first, len, s, true) {""","""                if lout && !find_copy(p, b, first, len, s, true) {""")
