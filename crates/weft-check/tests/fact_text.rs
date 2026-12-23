//! The Datalog text of the input facts (`bridge::facts_text`) says the same as
//! the tables that the verified checks read (trusted-base item T4,
//! `docs/plan/trusted-base.md`). The test reads the text back into typed
//! relations (`common/read_back.rs`) and compares each relation with the
//! tables, for the facts of each component of each corpus program, before and
//! after the prune step. `agreement_random.rs` does the same on random facts.

use std::fs;
use std::path::Path;

use weft_check::check_source;
use weft_sema::Options;

#[path = "common/read_back.rs"]
mod read_back;

#[test]
fn the_text_of_the_facts_reads_back_into_the_tables() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut paths: Vec<_> = fs::read_dir(root.join("tests/programs"))
        .expect("tests/programs exists")
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|x| x == "wf"))
        .collect();
    paths.sort();
    let mut seen = 0usize;
    let mut failures = Vec::new();
    for path in paths {
        let src = fs::read_to_string(&path).expect("the program is readable");
        let name = path
            .file_name()
            .map_or_else(String::new, |n| n.to_string_lossy().into_owned());
        let c = check_source(&name, &src, Options::from_markers(&src));
        if !c
            .analysis
            .ir_scope
            .as_ref()
            .is_some_and(weft_sema::Scope::in_scope)
        {
            continue;
        }
        let built = weft_sema::irbuild::build(&c.analysis);
        let (_, comps) = weft_sema::factgen::full_components(&c.analysis, built);
        let Ok(comps) = comps else {
            continue;
        };
        for comp in &comps {
            let mut pruned = comp.facts.clone();
            weft_sema::factgen::prune::prune(&mut pruned);
            for (when, f) in [("before", &comp.facts), ("after", &pruned)] {
                seen += 1;
                for d in read_back::differences(f) {
                    failures.push(format!("{name}: `{}` ({when} the prune step): {d}", f.name));
                }
            }
        }
    }
    eprintln!("fact text: {seen} fact sets");
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    assert!(seen > 6000, "too few fact sets: {seen}");
}
