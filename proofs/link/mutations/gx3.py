# DESC: Effect names: `number_lists` gives the numbers of all the names to each list (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_names.rs"
sub(d,f,'        let part = ids_part(&ids, offs[i], lists[i].len());','        let part = ids_part(&ids, 0, lists[i].len());')
