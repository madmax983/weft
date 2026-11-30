//! The typed ECS example: semantics, checker agreement, and reference boundaries.

#![allow(clippy::unwrap_used, clippy::expect_used)]

use weft_check::{agreement, check_source, Checked};
use weft_interp::{run_main, run_tests, Engine, RunOptions};
use weft_sema::Options;
use weft_syntax::diag::{Code, Severity};
use weft_syntax::SourceFile;

const ECS: &str = include_str!("../../../examples/ecs/ecs.wf");

fn checked() -> Checked {
    let c = check_source("ecs.wf", ECS, Options::default());
    let file = SourceFile::new("ecs.wf", ECS);
    let errors: String = c.diags.iter().map(|d| d.render(&file)).collect();
    assert!(c.ok(), "{errors}");
    c
}

#[test]
fn ecs_agrees_with_the_spec() {
    let c = checked();
    assert!(agreement(&c).is_ok(), "checker and spec differ");
}

#[test]
fn ecs_contracts_run_on_both_engines() {
    let c = checked();
    for engine in [Engine::Ast, Engine::Ir] {
        for (seed, workers) in [(1, 1), (42, 4)] {
            let opts = RunOptions {
                engine,
                seed,
                workers,
                oracle: true,
                max_steps: Some(5_000_000),
                ..RunOptions::default()
            };
            let results = run_tests(&c, &opts);
            assert_eq!(results.len(), 20);
            for result in results {
                assert!(
                    result.message.is_none(),
                    "{engine:?}: {}: {:?}",
                    result.name,
                    result.message
                );
                assert!(
                    result.outcome.fallback.is_none(),
                    "IR must run without fallback"
                );
            }
        }
    }
}

#[test]
fn structural_changes_reject_live_component_references() {
    for change in [
        "spawn(w, Position(0, 0), None, 1)",
        "despawn(w, Entity(0, 0))",
        "set_velocity(w, Entity(0, 0), None)",
        "let b = command_buffer(); enqueue(&b, Despawn(Entity(0, 0))); flush(w, b)",
    ] {
        let src = format!(
            "{ECS}\nfn invalid_reference(w: &World) {{\n\
             let p = &w.moving.positions[0]\n{change}\nprint(p.x)\n}}\n"
        );
        let c = check_source("ecs-negative.wf", &src, Options::default());
        let errors: Vec<_> = c
            .diags
            .iter()
            .filter(|d| d.severity == Severity::Error)
            .collect();
        assert_eq!(errors.len(), 1, "{change}: {errors:?}");
        assert_eq!(errors[0].code, Code::W0301, "{change}");
        assert!(agreement(&c).is_ok(), "negative case disagrees: {change}");
    }
}

/// Check `body` appended to the example. Expect one error with `code`.
fn rejects(body: &str, code: Code) {
    let src = format!("{ECS}\n{body}\n");
    let c = check_source("ecs-negative.wf", &src, Options::default());
    let errors: Vec<_> = c
        .diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert_eq!(errors.len(), 1, "{body}: {errors:?}");
    assert_eq!(errors[0].code, code, "{body}");
    assert!(agreement(&c).is_ok(), "negative case disagrees: {body}");
}

const RECORD: &str = "handle Commands { fn defer(c) { buf.q.push(c); resume(()) } }";

#[test]
fn a_command_buffer_must_reach_the_barrier() {
    rejects(
        &format!(
            "fn forgets(w: &World) {{\n\
             let buf = command_buffer()\n\
             {RECORD} in collect_dead(w)\n}}"
        ),
        Code::W0601,
    );
}

#[test]
fn a_command_buffer_flushes_once() {
    rejects(
        "fn twice(w: &World) -> usize / mut(w.slots, w.free, w.moving, w.still) {\n\
         let buf = command_buffer()\n\
         flush(w, buf) + flush(w, buf)\n}",
        Code::W0302,
    );
}

#[test]
fn a_buffer_without_on_abort_cannot_cross_a_failing_system() {
    rejects(
        "linear struct Raw { q: Vec<Command> }\n\
         fn raw() -> Raw { Raw { q: Vec.new() } }\n\
         fn unraw(r: Raw) { let Raw(q) = r }\n\
         fn bad_frame(w: &World) / fail {\n\
         let r = raw()\n\
         check_arena(w, 10)\n\
         unraw(r)\n}",
        Code::W0602,
    );
}

#[test]
fn a_system_must_declare_the_commands_effect() {
    rejects(
        "fn sneaky(w: &World) / mut(w.moving.positions[]) {\n\
         defer(Despawn(Entity(0, 0)))\n}",
        Code::W0702,
    );
}

#[test]
fn an_immediate_handler_conflicts_with_the_system_it_handles() {
    // The handler footprint changes the tables that `collect_dead` reads.
    rejects(
        "fn now(w: &World, c: Command) / mut(w.slots, w.free, w.moving, w.still) {\n\
         let b = command_buffer(); enqueue(&b, c); flush(w, b)\n}\n\
         fn immediate(w: &World) / mut(w.slots, w.free, w.moving, w.still) {\n\
         handle Commands { fn defer(c) { now(w, c); resume(()) } } in collect_dead(w)\n}",
        Code::W0312,
    );
}

#[test]
fn a_component_reference_ends_at_the_flush() {
    let body = |after: &str| {
        format!(
            "fn held(w: &World) / mut(w.slots, w.free, w.moving, w.still) {{\n\
             let p = &w.moving.positions[0]\n\
             let buf = command_buffer()\n\
             {RECORD} in collect_dead(w)\n\
             print(p.x)\n\
             flush(w, buf)\n{after}}}"
        )
    };
    // Recording a command keeps the reference valid.
    let src = format!("{ECS}\n{}\n", body(""));
    let c = check_source("ecs-held.wf", &src, Options::default());
    assert!(c.ok(), "{:?}", c.diags);
    assert!(agreement(&c).is_ok());
    // The flush is the barrier.
    rejects(&body("print(p.x)\n"), Code::W0301);
}

const STRUCTURAL: &str = "mut(w.slots, w.free, w.moving, w.still), async";

#[test]
fn a_stage_cannot_read_a_column_that_another_task_writes() {
    rejects(
        &format!(
            "fn bad_stage(w: &World) / {STRUCTURAL} {{\n\
             scope {{ s =>\n\
             s.spawn(|| damage_rows(&w.moving.health, 1))\n\
             let t = s.spawn(|| reap_task(&w.moving.entities, &w.moving.health, &w.slots))\n\
             discard(t.join())\n\
             }}\n}}"
        ),
        Code::W0405,
    );
}

#[test]
fn a_stage_of_whole_world_systems_conflicts() {
    // `damage(w, 1)` reads every place in `w`, also the Position column.
    rejects(
        &format!(
            "fn bad_stage(w: &World) / {STRUCTURAL} {{\n\
             scope {{ s =>\n\
             s.spawn(|| integrate(w))\n\
             s.spawn(|| damage(w, 1))\n\
             }}\n}}"
        ),
        Code::W0405,
    );
}

#[test]
fn a_task_cannot_defer_through_the_frame_handler() {
    rejects(
        &format!(
            "fn bad_frame(w: &World) / {STRUCTURAL} {{\n\
             let buf = command_buffer()\n\
             {RECORD} in {{\n\
             scope {{ s => s.spawn(|| collect_dead(w)) }}\n\
             }}\n\
             flush(w, buf)\n}}"
        ),
        Code::W0314,
    );
}

#[test]
fn tasks_cannot_share_one_command_buffer() {
    rejects(
        &format!(
            "fn bad_frame(w: &World) / {STRUCTURAL} {{\n\
             let buf = command_buffer()\n\
             scope {{ s =>\n\
             s.spawn(|| enqueue(&buf, Despawn(Entity(0, 0))))\n\
             s.spawn(|| enqueue(&buf, Despawn(Entity(1, 0))))\n\
             }}\n\
             flush(w, buf)\n}}"
        ),
        Code::W0405,
    );
}

#[test]
fn the_parallel_demo_matches_on_many_schedules() {
    let c = checked();
    for engine in [Engine::Ast, Engine::Ir] {
        for (seed, workers) in [(1, 1), (3, 2), (42, 4), (7, 8)] {
            let out = run_main(
                &c,
                &RunOptions {
                    engine,
                    seed,
                    workers,
                    oracle: true,
                    max_steps: Some(5_000_000),
                    ..RunOptions::default()
                },
            )
            .expect("the ECS demo runs");
            assert_eq!(
                out.stdout, "entities=64 ticks=10 checksum=12768\n",
                "{engine:?} seed {seed} workers {workers}"
            );
        }
    }
}

#[test]
fn conflicting_tasks_are_rejected() {
    let src = format!(
        "{ECS}\nfn conflicting(w: &World) {{\n\
         scope {{ s =>\n\
         s.spawn(|| integrate(w))\n\
         s.spawn(|| print(w.moving.positions[0].x))\n\
         }}\n}}\n"
    );
    let c = check_source("ecs-conflict.wf", &src, Options::default());
    assert!(c.diags.iter().any(|d| d.code == Code::W0405));
    assert!(agreement(&c).is_ok());
}

#[test]
fn ecs_demo_has_a_fixed_result() {
    let c = checked();
    let out = run_main(
        &c,
        &RunOptions {
            oracle: true,
            max_steps: Some(5_000_000),
            ..RunOptions::default()
        },
    )
    .expect("the ECS demo runs");
    assert_eq!(out.stdout, "entities=64 ticks=10 checksum=12768\n");
}
