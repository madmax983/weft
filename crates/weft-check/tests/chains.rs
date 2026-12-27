//! Parallel chains (stage F1 of ADR 0029). The corpus program 376 has the
//! clean cases and the races. Here are the messages, the cases with no proof
//! yet, and the chains that have no join.

use weft_check::check_source;
use weft_sema::Options;
use weft_syntax::diag::{Diagnostic, Severity};

/// The errors of the program `src` after a struct type.
fn errors(src: &str) -> Vec<Diagnostic> {
    let src = format!("struct P {{ x: u64 }}\n{src}\nfn main() {{}}");
    let mut diags = check_source("chains", &src, Options::default()).diags;
    diags.retain(|d| d.severity == Severity::Error);
    diags
}

fn codes(src: &str) -> Vec<String> {
    let codes = errors(src).into_iter();
    codes.map(|d| format!("{:?}", d.code)).collect()
}

/// The function `f` with the statement `body` over `v: &{ty}`.
fn over(ty: &str, body: &str) -> String {
    format!("fn f(v: &{ty}) / mut(v[]..), par {{ {body} }}")
}

#[test]
fn an_item_that_is_a_reference_can_be_the_value_of_another_item() {
    let write = "v.par_iter().for_each(|p| { p.x = 1 })";
    assert_eq!(codes(&over("Vec<&P>", write)), ["W0405"]);
    let read = "let r = v.par_iter().map(|p| p.x).collect()";
    assert!(codes(&over("Vec<&P>", read)).is_empty());
}

#[test]
fn a_list_of_the_items_keeps_their_places() {
    let src = |then: &str| {
        format!(
            "fn f(v: &Vec<P>) -> u64 / mut(v), par {{
                 let r = v.par_iter().map(|p| p).collect()
                 {then}
                 r[0].x
             }}"
        )
    };
    assert_eq!(codes(&src("v.push(P { x: 1 })")), ["W0301"]);
    assert!(codes(&src("v[0].x = 2")).is_empty());
}

/// Stage F4 of ADR 0029: the body does not know that two runs of `f` get
/// different items.
#[test]
fn a_step_that_is_a_parameter_can_get_values_only() {
    let src = |step: &str| {
        format!("fn f(v: &Vec<u64>, g: fn({step}) -> u64) / par {{ let r = v.par_iter()")
    };
    let values = format!("{}.map(|x| x + 0).map(g).collect() }}", src("u64"));
    assert!(codes(&values).is_empty(), "{:?}", codes(&values));
    let items = format!("{}.map(g).collect() }}", src("&u64"));
    assert_eq!(codes(&items), ["W0405"]);
}

#[test]
fn a_chain_needs_a_join() {
    for body in [
        "v.par_iter()",
        "v.par_chunks(2)",
        "let c = v.par_iter().map(|p| p.x)",
        "for p in v.par_iter() { }",
    ] {
        let e = errors(&over("Vec<P>", body));
        assert_eq!(e.len(), 1, "{body}: {e:?}");
        assert_eq!(e[0].message, "this parallel chain does not end");
    }
    let e = errors(&over(
        "Vec<P>",
        "v.par_iter().filter(|p| p.x > 1).collect()",
    ));
    assert_eq!(e.len(), 1, "{e:?}");
    assert_eq!(e[0].message, "a parallel chain has no step `filter`");
}

#[test]
fn chains_nest_to_a_limit() {
    let nest = |n: usize| {
        let ty = format!("{}u64{}", "Vec<".repeat(n), ">".repeat(n));
        let mut body = "let z = x0".to_string();
        for i in 0..n {
            let from = if i + 1 == n {
                "v".into()
            } else {
                format!("x{}", i + 1)
            };
            body = format!("{from}.par_iter().for_each(|x{i}| {{ {body} }})");
        }
        codes(&format!("fn f(v: &{ty}) / par {{ {body} }}"))
    };
    assert!(nest(4).is_empty());
    assert_eq!(nest(5), ["W0115"]);
}

/// The code of a chain has hidden names, and two copies of each step. No
/// message shows them.
#[test]
fn a_message_names_the_chain() {
    let bodies = [
        "let n = 0; v.par_iter().for_each(|p| { n += 1 })",
        "v.par_iter().for_each(|p| { p.x = v[0].x })",
        "v.par_chunks(2).for_each(|c| { v.push(P { x: 1 }) })",
        "v.par_iter().map(|p, q| 1).collect()",
        "v.par_iter().map(|p| p.zz).collect()",
        "v.par_iter().map(3).collect()",
        "v.par_chunks(true).for_each(|c| { })",
        "let r: Vec<bool> = v.par_iter().map(|p| p.x).collect()",
    ];
    for body in bodies {
        let e = errors(&over("Vec<P>", body));
        assert!(!e.is_empty(), "{body}");
        let mut texts: Vec<String> = Vec::new();
        for d in &e {
            let mut text = format!("{} {:?}", d.message, d.span);
            for n in &d.notes {
                text.push_str(&n.text);
            }
            for hidden in ["' ", "'0", "[..k]", "[k..]", "`fork`", "fork task"] {
                assert!(!text.contains(hidden), "{body}: {text}");
            }
            assert!(!texts.contains(&text), "{body}: two times: {text}");
            texts.push(text);
        }
    }
}

#[test]
fn a_method_of_the_program_can_start_a_chain() {
    let src = "struct Bag { ps: Vec<P> }
         impl Bag { fn par_iter(self) -> &[P] in self.ps[] { &self.ps[] } }
         fn f(b: &Bag) / par, mut(b.ps[].x) { b.par_iter().for_each(|p| { p.x = 1 }) }";
    assert!(codes(src).is_empty(), "{:?}", codes(src));
}
