# DESC: vrules: W0203 reads only the last fact of the bucket of a parameter (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/sig_rules.rs"
sub(d,f,'            let nx = idx.next[cur];\n            proof {\n                assert(spec_last_before(idx.hs@, idx.hs@[cur as int], cur as int, idx.next@[cur as int]));\n            }\n            cur = nx;\n        }\n        proof {\n            if !inside && s_arg_inside(','            let nx = NONE;\n            cur = nx;\n        }\n        proof {\n            if !inside && s_arg_inside(')
