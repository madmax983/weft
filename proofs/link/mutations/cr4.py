# DESC: R-LATE exec: `late_quiet` does not check that the seen blocks are closed under the successors (`kont_late.rs`).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/kont_late.rs"
sub(d,f,"""                let t = row[k];
                if !seen[t] {
                    return false;
                }""","""                let t = row[k];""")
