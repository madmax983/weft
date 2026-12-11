# DESC: Cover: `uncovered` looks up each key in an empty index (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/verdict.rs"
sub(d,f,'    let p = sort_index(have);\n','    let p: Vec<usize> = Vec::new();\n')
