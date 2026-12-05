# DESC: L5 mirror: a perform of an effect out of the row gets capability 0 (`r_cap`).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/rows_link.rs"
sub(d,f,"""        (choose|i: int| 0 <= i < row.len() && row[i] == e) as nat
    } else {
        row.len()
    }""","""        (choose|i: int| 0 <= i < row.len() && row[i] == e) as nat
    } else {
        0
    }""")
