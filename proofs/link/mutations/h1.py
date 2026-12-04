# DESC: `mutation_kills` does not check a wildcard change (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/w0301.rs"
sub(d,f,"        match self.outer[m] {\n","        match None::<usize> {\n")
