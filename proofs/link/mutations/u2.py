# DESC: Wildcard places: `spec_covers` and `has_group` let a group that is not a wildcard group cover a wildcard group with the same path (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"        !wild && g.path@ == path\n","        g.path@ == path\n")
sub(d,f,"                !wild && cat_is(s[j].path.as_slice(), p, c)\n","                cat_is(s[j].path.as_slice(), p, c)\n")
