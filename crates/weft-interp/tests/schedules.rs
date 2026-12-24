//! Coverage of schedules: seeded runs reach each order that the scheduler
//! allows, and one seed always gives one order (ADR 0010).
//!
//! The virtual clock moves only when each task waits. So a task that sleeps
//! does not wake before each ready task ran up to its next wait.

#![allow(clippy::unwrap_used, clippy::expect_used, missing_docs)]

use std::collections::BTreeSet;

use weft_interp::{run_main, run_tests, RunOptions, TraceEvent};
use weft_sema::Options;

/// The number of seeds that a coverage test tries. With 36 equal orders, the
/// chance that a set of seeds misses one is about 1 in 600000. The seeds are
/// fixed, so the test gives the same result on each run.
const SEEDS: u64 = 600;

fn opts(seed: u64, workers: usize) -> RunOptions {
    RunOptions {
        seed,
        workers,
        max_steps: Some(1_000_000),
        ..RunOptions::default()
    }
}

/// The outputs of `main` of `src` over the seeds.
fn main_orders(src: &str, workers: usize) -> BTreeSet<String> {
    let c = weft_check::check_source("t", src, Options::default());
    (0..SEEDS)
        .map(|seed| run_main(&c, &opts(seed, workers)).unwrap().stdout)
        .collect()
}

/// The output of the one test of `src`. The run has a fixed seed: only the
/// seed of the simulation can change the order.
fn sim_order(src: &str) -> String {
    let c = weft_check::check_source("t", src, Options::default());
    let ts = run_tests(&c, &opts(0, 4)).unwrap();
    assert!(ts.iter().all(|t| t.passed), "{src}");
    ts.into_iter().map(|t| t.outcome.stdout).collect()
}

/// The outputs of a simulation of `body` over the seeds of the simulation.
fn sim_orders(items: &str, workers: usize, body: &str) -> BTreeSet<String> {
    (0..SEEDS)
        .map(|seed| {
            sim_order(&format!(
                "{items}\ntest \"t\" {{ sim.run(seed: {seed}, workers: {workers}) {{ {body} }} }}"
            ))
        })
        .collect()
}

/// Each order of `n` tasks, as lists of task numbers from 1.
fn permutations(n: usize) -> Vec<Vec<usize>> {
    if n == 0 {
        return vec![Vec::new()];
    }
    let mut out = Vec::new();
    for p in permutations(n - 1) {
        for at in 0..=p.len() {
            let mut q = p.clone();
            q.insert(at, n);
            out.push(q);
        }
    }
    out
}

/// One line for each task of `p`: `tag` and the number of the task.
fn lines(tag: &str, p: &[usize]) -> String {
    p.iter()
        .fold(String::new(), |out, i| out + tag + &i.to_string() + "\n")
}

/// The outputs where the first lines come in each order, and then the second
/// lines in each order: a sleep ends after each ready task ran.
fn two_rounds(n: usize) -> BTreeSet<String> {
    let ps = permutations(n);
    ps.iter()
        .flat_map(|a| ps.iter().map(move |b| lines("a", a) + &lines("b", b)))
        .collect()
}

const WORK: &str = "fn work(id: u64) / clock { print(\"a{id}\"); sleep(1.ms); print(\"b{id}\") }";
const THREE: &str =
    "scope { s => s.spawn(|| work(1))\n s.spawn(|| work(2))\n s.spawn(|| work(3)) }";

#[test]
fn a_run_reaches_each_order_of_ready_tasks() {
    let src = format!("{WORK}\nfn main() / io {{ {THREE} }}");
    let want = two_rounds(3);
    assert_eq!(want.len(), 36);
    for workers in [1, 2, 4] {
        assert_eq!(main_orders(&src, workers), want, "workers {workers}");
    }
}

#[test]
fn a_simulation_reaches_each_order_of_ready_tasks() {
    let want = two_rounds(3);
    for workers in [1, 4] {
        assert_eq!(sim_orders(WORK, workers, THREE), want, "workers {workers}");
    }
}

/// Tasks that share an `Rc` stay on one worker. Their order is still free.
#[test]
fn pinned_tasks_run_in_each_order() {
    let src = "struct N { v: u64 }\nfn main() / io {\n let r = Rc.new(N { v: 0 })\n scope { s =>\n s.spawn(|| print(r.v + 1))\n s.spawn(|| print(r.v + 2))\n s.spawn(|| print(r.v + 3))\n }\n}";
    let c = weft_check::check_source("t", src, Options::default());
    let o = run_main(&c, &opts(0, 4)).unwrap();
    assert!(!o.trace.iter().any(|e| matches!(
        e,
        TraceEvent::Spawn {
            stealable: true,
            ..
        }
    )));
    let want: BTreeSet<String> = permutations(3).iter().map(|p| lines("", p)).collect();
    assert_eq!(main_orders(src, 4), want);
}

/// The clock rule: an earlier deadline always comes first.
#[test]
fn sleeps_end_in_the_order_of_their_deadlines() {
    let body = "scope { s => s.spawn(|| { sleep(20.ms); print(\"late\") })\n s.spawn(|| { sleep(10.ms); print(\"early\") }) }";
    let want = BTreeSet::from(["early\nlate\n".to_owned()]);
    assert_eq!(
        main_orders(&format!("fn main() / io {{ {body} }}"), 4),
        want
    );
    assert_eq!(sim_orders("", 4, body), want);
}

/// The number of workers names the worker of a task. It does not change the
/// order, so a seed replays on each number of workers.
#[test]
fn the_order_does_not_depend_on_the_workers() {
    let src = format!("{WORK}\nfn main() / io {{ {THREE} }}");
    let c = weft_check::check_source("t", &src, Options::default());
    for seed in 0..50 {
        let want = run_main(&c, &opts(seed, 1)).unwrap().stdout;
        for workers in [2, 3, 8] {
            let got = run_main(&c, &opts(seed, workers)).unwrap().stdout;
            assert_eq!(got, want, "seed {seed}, workers {workers}");
        }
    }
}

/// Runs the tests of `src` with a seed and gives their lines in order.
fn test_lines(src: &str, seed: u64) -> Vec<String> {
    let c = weft_check::check_source("t", src, Options::default());
    let ts = run_tests(&c, &opts(seed, 4)).unwrap();
    assert!(ts.iter().all(|t| t.passed), "{ts:?}");
    ts.iter()
        .flat_map(|t| t.outcome.stdout.lines())
        .map(str::to_owned)
        .collect()
}

/// Each simulation has its own clock: an advance in one simulation does not
/// move the clock of another one, end its sleeps or pass its deadlines, and
/// the same holds for the clock of the run (ADR 0010).
#[test]
fn an_advance_moves_only_the_clock_of_its_simulation() {
    let src = r#"
fn sleeper(name: String) / clock {
    let t = Clock.now()
    sleep(1.ms)
    print("{name} {t} {Clock.now()}")
}
fn bounded() / clock {
    handle Fail { fn fail(m) { print("timed out: {m}") } } in {
        with_timeout(5.ms) { sleep(1.ms); print("in time") }
    }
}
test "two simulations and the run" { scope { s =>
    s.spawn(|| sim.run(seed: 1) { sim.clock.advance(30.s); sleep(1.ms); print("a {Clock.now()}") })
    s.spawn(|| sim.run(seed: 2) { sleeper("b") })
    s.spawn(|| sim.run(seed: 3) { bounded() })
    s.spawn(|| sleeper("run"))
} }
"#;
    let want = ["a 30001ms", "b 0s 1ms", "in time", "run 0s 1ms"];
    for seed in 0..60 {
        let mut got = test_lines(src, seed);
        got.sort();
        assert_eq!(got, want, "seed {seed}");
    }
}

/// An advance ends the sleeps of its simulation in the order of their
/// deadlines, and moves the later ones closer.
#[test]
fn an_advance_fires_the_timers_of_its_simulation_in_order() {
    let src = r#"
test "t" { sim.run(seed: 1) { scope { s =>
    s.spawn(|| { sleep(3.ms); print("3 at {Clock.now()}") })
    s.spawn(|| { sleep(2.ms); print("2 at {Clock.now()}") })
    s.spawn(|| { sleep(50.ms); print("50 at {Clock.now()}") })
    sleep(1.ms)
    sim.clock.advance(20.ms)
} } }
"#;
    for seed in 0..60 {
        let mut got = test_lines(src, seed);
        assert_eq!(got.len(), 3, "{got:?}");
        assert_eq!(got.pop().unwrap(), "50 at 50ms", "seed {seed}");
        got.sort();
        assert_eq!(got, ["2 at 21ms", "3 at 21ms"], "seed {seed}");
    }
}

/// A `with_timeout` outside a simulation uses the clock outside it.
#[test]
fn an_advance_does_not_pass_a_deadline_outside_its_simulation() {
    let src = r#"test "t" {
    handle Fail { fn fail(m) { print("timed out: {m}") } } in {
        with_timeout(5.ms) { sim.run(seed: 1) { sim.clock.advance(30.s); sleep(1.ms); print("done") } }
    }
}"#;
    assert_eq!(test_lines(src, 0), ["done"]);
}
