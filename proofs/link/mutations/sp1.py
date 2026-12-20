# DESC: Spared values: `spec_live_ok` asks for no abort point at a node that can abort, for any value (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""                && !crate::flows::spec_has(f.unwound_at@, v, n) && !crate::flows::spec_spared_at(f, v, n)
                ==> spec_aborts_at(""","""                && !crate::flows::spec_has(f.unwound_at@, v, n) && !crate::flows::spec_spared_at(f, v, n) && false
                ==> spec_aborts_at(""")
