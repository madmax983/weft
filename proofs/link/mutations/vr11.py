# DESC: vrules: the spec and the code of `pinned` both forget `nonportable(V)` (only the vacuity guard sees it).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/task_modes.rs"
sub(d,f,'    ||| spec_flag(f.nonportable@, x.1.spec_ix() as int)\n    ||| f.mut_through@.contains(x) && !spec_flag(f.uniq@, x.1.spec_ix() as int)','    ||| f.mut_through@.contains(x) && !spec_flag(f.uniq@, x.1.spec_ix() as int)')
sub(d,f,'        let pins = flag(f.nonportable, v.ix()) || (has_mut(f, &keys, &idx, x) && !flag(f.uniq, v.ix()));','        let pins = has_mut(f, &keys, &idx, x) && !flag(f.uniq, v.ix());')
