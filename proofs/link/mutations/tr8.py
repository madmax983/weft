# DESC: `embed_instr` gives an `InvokeRet` no result.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/embed_link.rs"
sub(d,f,"            ret: Some(Ret { dst: hid(n), arg: arg as nat, path: embed_path(path@), up: up as nat }),\n            once: false,","            ret: None,\n            once: false,")
