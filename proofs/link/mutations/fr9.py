# DESC: Ids: `of_ix` cuts an index above `u32::MAX`.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ids.rs"
sub(d,f,'                if i <= u32::MAX as usize {','                if true {')
