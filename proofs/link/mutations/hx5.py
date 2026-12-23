# DESC: Exact homes link: `thm_homes_owned` does not give that a variable of the facts with no owner row has no home.
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/homes_link.rs"
sub(d,f,"""            0 <= i < pairs.len() ==> (spec_home_is(homes, pairs[i].0, x) <==> spec_owned(rows, vars[i], x)),
        forall|w: usize, x: usize| #[trigger] spec_home_is(homes, w, x) ==> owned_home(b, rows, vars, pairs, w, x),
{
    assert forall""","""            0 <= i < pairs.len() ==> (spec_owned(rows, vars[i], x) ==> spec_home_is(homes, pairs[i].0, x)),
        forall|w: usize, x: usize| #[trigger] spec_home_is(homes, w, x) ==> owned_home(b, rows, vars, pairs, w, x),
{
    assert forall""")
