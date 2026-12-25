# DESC: `ret_missing` does not check the anchor of an `InvokeRet` (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"            if !anchor_caps(caps.as_slice(), *arg, *up, b.groups.as_slice()) {\n","            if false && !anchor_caps(caps.as_slice(), *arg, *up, b.groups.as_slice()) {\n")
