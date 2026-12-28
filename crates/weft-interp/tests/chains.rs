//! Runs of parallel chains (stages F1 and F2 of ADR 0029): the tasks, their orders,
//! and the oracles. `tests/programs/parallel_chains.wf` has the results.

#![allow(clippy::unwrap_used, clippy::expect_used, missing_docs)]

use std::collections::BTreeSet;

use weft_interp::{run_main, RunOptions, RunOutcome, TraceEvent};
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
        ("v.par_iter().zip(v.par_iter()).for_each(|x, y| { })", 5),
        ("(2..9).par_iter().map(|i| i + 1).collect()", 7),
        // The items, then 2 + 1 + 1 pairs.
        ("v.par_iter().map(|x| x + 0).reduce(0, |a, b| a + b)", 9),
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

/// `split` at the largest power of two below the number of items.
fn tree(items: &[u64]) -> String {
    match items {
        [] => String::new(),
        [x] => x.to_string(),
        _ => {
            let k = items.len().next_power_of_two() / 2;
            format!("({} {})", tree(&items[..k]), tree(&items[k..]))
        }
    }
}

#[test]
fn reduce_has_one_tree_for_each_number_of_items() {
    for n in 0..18u64 {
        let src = format!(
            "fn main() {{
                 let t = (0..{n}).par_iter().map(|i| \"{{i}}\")
                     .reduce(\"s\", |a, b| \"({{a}} {{b}})\")
                 print(t)
             }}"
        );
        let items: Vec<u64> = (0..n).collect();
        let want = if n == 0 {
            "s\n".to_string()
        } else {
            format!("(s {})\n", tree(&items))
        };
        for seed in 0..5 {
            assert_eq!(run(&src, seed).stdout, want, "{n} items");
        }
    }
}

/// The source comes before the size of the chunks, as in each method call.
#[test]
fn the_parts_of_a_chain_run_from_left_to_right() {
    let src = "struct Q { v: Vec<u64> }
         fn list() -> Vec<u64> { print(\"list\"); [1, 2, 3] }
         fn at(i: usize) -> usize { print(\"at {i}\"); i }
         fn size(n: usize) -> usize { print(\"size {n}\"); n }
         fn start() -> u64 { print(\"start\"); 0 }
         fn main() {
             let qs = [Q { v: [1] }, Q { v: [2, 3] }]
             let t = list().par_chunks(size(2)).zip(qs[at(1)].v.par_chunks(size(1)))
                 .map(|a, b| a[0] * b[0]).reduce(start(), |a, b| a + b)
             print(\"{t}\")
         }";
    assert_eq!(
        run(src, 0).stdout,
        "list\nsize 2\nat 1\nsize 1\nstart\n11\n"
    );
}

#[test]
fn the_size_of_the_chunks_does_not_change_the_source() {
    let src = "fn main() {
        let vs = [[10], [20]]
        let i: usize = 0
        let r = vs[i].par_chunks({ i = 1; 1 }).map(|c| c[0] + 0).collect()
        print(\"{r[0]} {i}\")
    }";
    assert_eq!(run(src, 0).stdout, "10 1\n");
}

#[test]
fn a_later_part_of_a_chain_does_not_change_an_earlier_step() {
    let src = "fn main() {
        let f = |x: u64| x + 1
        let r = (0..1).par_iter().map(f).map({ f = |x: u64| x + 10; |x: u64| x }).collect()
        let g = |x: u64| x + 1
        let t = (0..2).par_iter().map(g).reduce({ g = |x: u64| x + 10; 0 }, |a, b| a + b)
        let h = |x: u64| \"a{x}\"
        let s = (0..1).par_iter().map(h).reduce(\"{{ h = |x: u64| \"b{x}\"; 7 }}\", |a, b| \"{a}{b}\")
        print(\"{r[0]} {t} {s}\")
    }";
    assert_eq!(run(src, 0).stdout, "1 3 7a0\n");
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
             let best = first.par_iter().reduce(first.get(0), |a, b| if a.x > b.x { a } else { b })
             assert best.x == 9
             let w = [1, 2, 3]
             v.par_iter().zip(w.par_chunks(1)).enumerate().for_each(|_, q, c| {
                 q.ps.push(P { x: c[0], tags: [c[0]] })
             })
             let all = v.par_iter().map(|q| [q.ps.get(0)]).reduce([], |a, b| { a.append(b); a })
             all[2].x = 77
             assert v[2].ps[0].x == 77
         }",
        3,
    );
}
