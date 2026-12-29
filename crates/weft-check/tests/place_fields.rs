//! Clean programs with a place field of a struct (`r: &u64 in self.b[]`) in a
//! list and in an `Rc` object (`docs/ir.md` 6.6).
//!
//! They are not in the corpus, because the proofs of track P do not have a
//! store to such a field yet, and each clean body of the corpus has a proof.

use weft_check::check_source;
use weft_sema::Options;

const HEAD: &str = "struct P: !Move { b: Vec<u64>, r: &u64 in self.b[] }
fn mk() -> P { P { b: [1, 2] } }
";

/// The codes of the errors of the program `HEAD` and `body`.
fn codes(body: &str) -> Vec<String> {
    let c = check_source("t.wf", &format!("{HEAD}{body}"), Options::default());
    c.diags
        .iter()
        .map(|d| d.code.as_str().to_string())
        .collect()
}

#[test]
fn a_store_gives_the_one_element_of_a_list_a_value() {
    let body = "fn f() { let l = [mk()]; l[0].r = &l[0].b[0]; print(l[0].r) }";
    assert_eq!(codes(body), Vec::<String>::new());
    // With two elements, the store can go to the other one.
    let body = "fn f() { let l = [mk(), mk()]; l[0].r = &l[0].b[0]; print(l[1].r) }";
    assert_eq!(codes(body), ["W0304"]);
}

#[test]
fn a_store_gives_the_one_object_a_value() {
    let body = "fn f() -> Rc<P> { let q = Rc.new(mk()); q.r = &q.b[0]; print(q.r); q }";
    assert_eq!(codes(body), Vec::<String>::new());
    let body = "fn f() -> Rc<P> { let q = Rc.new(mk()); print(q.r); q }";
    assert_eq!(codes(body), ["W0304"]);
}
