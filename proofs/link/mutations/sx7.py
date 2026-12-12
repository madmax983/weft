# DESC: Sorted index: `s_lex` puts a string before all strings (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/sorted.rs"
sub(d,f,'pub open spec fn s_lex(a: Seq<u8>, b: Seq<u8>, i: nat) -> bool\n    decreases a.len() - i,\n{\n    if i >= a.len() {\n        true\n    } else if i >= b.len() {\n        false\n','pub open spec fn s_lex(a: Seq<u8>, b: Seq<u8>, i: nat) -> bool\n    decreases a.len() - i,\n{\n    if i >= a.len() {\n        true\n    } else if i >= b.len() {\n        true\n')
