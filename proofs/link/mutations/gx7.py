# DESC: `param_rooted`: the root of a closure argument needs a declaration too (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/tables.rs"
sub(d,f,'                RootKind::Param | RootKind::Group => true,','                RootKind::Param | RootKind::Group | RootKind::Arg => true,')
