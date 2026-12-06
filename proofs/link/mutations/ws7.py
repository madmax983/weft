# DESC: W0301 search: `var_reach` takes the greatest rank of the gen nodes as the floor.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/w0301_search.rs"
sub(d,f,'''    let mut low: usize = usize::MAX;
    let mut k: usize = 0;
    while k < gn.len()''','''    let mut low: usize = 0;
    let mut k: usize = 0;
    while k < gn.len()''')
sub(d,f,'''        if rank[gn[k]] < low {
            low = rank[gn[k]];''','''        if rank[gn[k]] > low {
            low = rank[gn[k]];''')
