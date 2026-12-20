# DESC: Effects glue validation spec: a value with no slot can be live where an abort can end it (`spec_direct` without the abort premise; spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""    &&& !(crate::flows::spec_flag(f.may_abort@, n) && !crate::flows_linear::spec_ends_linear(f, v, n)
        && !crate::flows::spec_has(f.unwound_at@, v, n) && !crate::flows_linear::spec_has_on_abort(f, v)
        && !crate::flows::spec_spared_at(f, v, n))
""","")
