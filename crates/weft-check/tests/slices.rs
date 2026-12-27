//! Slices: the parts of a split and the whole slice (stage F0 of ADR 0029).
//!
//! The corpus program 390 has the errors. The programs here are clean but have no
//! proof yet, for a `Vec` also (a change of a part above a reference into
//! another part), so they are not in the corpus.

use weft_check::check_source;
use weft_sema::Options;
use weft_syntax::diag::Severity;

/// The codes of the errors of the program `src` after two struct types.
fn errors(src: &str) -> Vec<String> {
    let src = format!("struct P {{ x: u64 }}\nstruct Q {{ ps: Vec<P> }}\n{src}\nfn main() {{}}");
    check_source("slices", &src, Options::default())
        .diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| format!("{:?}", d.code))
        .collect()
}

/// A function that borrows from the low part of `v` and then changes `side`.
fn push_after_borrow(ty: &str, side: &str) -> String {
    format!(
        "fn f(v: &{ty}) -> u64 / mut(v[]) {{
             let (l, r) = v.split_mut(1)
             let e = l[0].ps.get(0)
             {side}[0].ps.push(P(1))
             e.x
         }}"
    )
}

#[test]
fn a_change_of_the_other_side_keeps_a_reference() {
    for ty in ["[Q]", "Vec<Q>"] {
        let e = errors(&push_after_borrow(ty, "r"));
        assert!(e.is_empty(), "{ty}: {e:?}");
    }
}

#[test]
fn a_change_of_the_same_side_or_of_the_whole_ends_a_reference() {
    for ty in ["[Q]", "Vec<Q>"] {
        for side in ["l", "v"] {
            let e = errors(&push_after_borrow(ty, side));
            assert_eq!(e, ["W0301"], "{ty}, {side}");
        }
    }
}

#[test]
fn a_program_cannot_give_methods_to_a_slice() {
    assert_eq!(errors("impl [P] { fn n(self) -> u64 { 1 } }"), ["W0109"]);
}
