# DESC: vrules: W0406 takes an aliased argument of another parameter of the call.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/sig_rules.rs"
sub(d,f,'            if ii == i {\n                proof {\n                    assert(aliased@[j as int] == x);','            if ii == ii {\n                proof {\n                    assert(aliased@[j as int] == x);')
