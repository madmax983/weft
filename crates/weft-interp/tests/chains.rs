//! Runs of parallel chains (stage F1 of ADR 0029): the tasks, their orders,
//! and the oracles. `tests/programs/parallel_chains.wf` has the results.

#![allow(clippy::unwrap_used, clippy::expect_used, missing_docs)]

use std::collections::BTreeSet;

use weft_interp::{run_main, RunOutcome, RunOptions, TraceEvent};
use weft_sema::Options;

fn run(src: &str, seed: u64) -> RunOutcome {
    let c = weft_check::check_source("t", src, Options::default());
    assert!(c.ok(), "{:?}", c.diags);
    let opts = RunOptions {
        seed,
        oracle: true,
        fact_oracle: true,
        max_steps: Some(1_000_000),
        ..RunOptions::default()
    };
    run_main(&c, &opts).unwrap()
}

#[test]
fn each_item_is_a_task() {
    for (chain, tasks) in [
        ("v.par_iter().for_each(|x| { })", 5),
        ("v.par_iter().map(|x| x + 1).map(|x| x + 1).collect()", 5),
        ("v.par_chunks(2).for_each(|c| { })", 3),
        ("v.par_chunks(5).for_each(|c| { })", 1),
    ] {
        let src = format!("fn main() {{ let v = [1, 2, 3, 4, 5]\n let r = {chain} }}");
        let spawns = run(&src, 0)
            .trace
            .iter()
            .filter(|e| matches!(e, TraceEvent::Spawn { .. }))
            .count();
        assert_eq!(spawns, tasks, "{chain}");
    }
}

#[test]
fn the_tasks_run_in_each_order_and_the_results_do_not_move() {
    let src = "fn main() {
        let v = [1, 2, 3]
        let r = v.par_iter().map(|x| { print(\"{x}\"); x * 2 }).collect()
        assert r[0] == 2 && r[1] == 4 && r[2] == 6
    }";
    let orders: BTreeSet<String> = (0..200).map(|seed| run(src, seed).stdout).collect();
    assert_eq!(orders.len(), 6);
}

/// The oracles check each access of each task: the facts of the two branches
/// cover what the items do.
#[test]
fn the_facts_cover_the_items() {
    run(
        "struct P { x: u64, tags: Vec<u64> }
         struct Q { ps: Vec<P> }
         fn grow(v: &Vec<Q>, k: u64) / mut(v[]..), par {
             v.par_iter().for_each(|q| {
                 q.ps.par_iter().for_each(|p| { p.x += k; p.tags.push(p.x) })
                 q.ps.push(P { x: k, tags: [] })
             })
             v.par_chunks(2).for_each(|c| { for q in c[] { q.ps[0].x = 9 } })
         }
         fn main() {
             let v = [Q { ps: [] }, Q { ps: [P { x: 1, tags: [] }] }, Q { ps: [] }]
             grow(&v, 3)
             let first = v.par_iter().map(|q| q.ps.get(0)).collect()
             assert first[1].x == 9
             assert v[1].ps[1].x == 3
         }",
        3,
    );
}
