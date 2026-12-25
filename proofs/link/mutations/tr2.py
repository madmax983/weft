# DESC: `spec_anchor_cap_one` does not look at the mutable captured references (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"        0 <= k < caps.len() && caps[k].1 ==> !#[trigger] spec_set_below_at(","        0 <= k < caps.len() && caps[k].1 && false ==> !#[trigger] spec_set_below_at(")
sub(d,f,"                0 <= i < k && caps@[i].1 ==> !#[trigger] spec_set_below_at(","                0 <= i < k && caps@[i].1 && false ==> !#[trigger] spec_set_below_at(")
sub(d,f,"        if caps[k].1 && set_below_at(gs[caps[k].0].as_slice(), ga.root, ga.path.as_slice(), len, ga.wild) {","        if false && caps[k].1 && set_below_at(gs[caps[k].0].as_slice(), ga.root, ga.path.as_slice(), len, ga.wild) {")
