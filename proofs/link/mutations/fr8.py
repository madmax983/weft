# DESC: Cover: `has_key_sorted` does not find a key when the diagnostics have one key (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/verdict.rs"
sub(d,f,'    let r = find(have, p, k);\n','    let r = find(have, p, k) && have.len() > 1;\n')
