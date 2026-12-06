# DESC: Lifecycle exec: `exit_clause` does not end a record that it does not drop (`lifecycle.rs`).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/lifecycle.rs"
sub(d,f,"""        let aborts = self.drop_now();
        if !aborts {
            self.end();
        }
        aborts""","""        let aborts = self.drop_now();
        aborts""")
