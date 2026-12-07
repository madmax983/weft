# DESC: Row form: `flag_col` gives `immovable` for `once`.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/tables.rs"
sub(d,f,'        } else if which == 2 {\n            f.once\n        } else if which == 3 {\n            f.immovable\n        } else if which == 4 {','        } else if which == 2 {\n            f.immovable\n        } else if which == 3 {\n            f.immovable\n        } else if which == 4 {')
