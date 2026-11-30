//! A reference to a copy value passes as the value at a call argument whose
//! parameter is not a reference (`unify_arg` in `weft-sema`). The IR engine
//! gets the copy from the IR. The AST engine gets it from the export
//! `FnFacts::arg_copies` (`Op::CopyArg`), also for a native function and a
//! parameter of a type parameter, where the machine does not know the type.
//!
//! Regression: `for c in from[] { into.push(c) }` stored the reference to the
//! element in `into` on the AST engine. After `from` went away, a read of
//! `into` was a read of a freed cell (the oracle found it in the ECS example).

#![allow(clippy::unwrap_used, clippy::expect_used, missing_docs)]

use weft_check::check_source;
use weft_interp::{run_main, Engine, RunOptions};
use weft_sema::{FactGen, Options};

/// Runs `fn main` of `src` on both engines and both fact pipelines with the
/// oracle on. Each run must give `want`.
fn same_output(src: &str, want: &str) {
    for facts in [FactGen::Old, FactGen::Ir] {
        let c = check_source(
            "arg-copies.wf",
            src,
            Options {
                facts,
                ..Options::default()
            },
        );
        assert!(c.ok(), "{facts:?}: {:?}", c.diags);
        for engine in [Engine::Ast, Engine::Ir] {
            let out = run_main(
                &c,
                &RunOptions {
                    engine,
                    oracle: true,
                    ..RunOptions::default()
                },
            )
            .unwrap_or_else(|e| panic!("{facts:?} {engine:?}: {e:?}"));
            assert_eq!(out.stdout, want, "{facts:?} {engine:?}");
        }
    }
}

const P: &str = "struct P { x: u64 }\n";

#[test]
fn a_loop_element_pushes_its_value() {
    same_output(
        &format!(
            "{P}fn move_all(into: &Vec<P>, from: Vec<P>) / mut(into) {{\n\
             for c in from[] {{ into.push(c) }}\n}}\n\
             fn main() {{\n\
             let a = Vec.new()\n\
             let b = Vec.new()\n\
             b.push(P(5))\n\
             b.push(P(6))\n\
             move_all(&a, b)\n\
             print(\"{{a[0].x}} {{a[1].x}}\")\n}}\n"
        ),
        "5 6\n",
    );
}

#[test]
fn a_type_parameter_gets_the_value() {
    same_output(
        &format!(
            "{P}fn keep<T>(v: &Vec<T>, x: T) / mut(v) {{ v.push(x) }}\n\
             fn main() {{\n\
             let a = Vec.new()\n\
             a.push(P(0))\n\
             let b = Vec.new()\n\
             b.push(P(3))\n\
             for c in b[] {{ keep(&a, c) }}\n\
             b.clear()\n\
             print(\"{{a.len()}} {{a[1].x}}\")\n}}\n"
        ),
        "2 3\n",
    );
}

#[test]
fn a_reference_parameter_still_gets_the_reference() {
    same_output(
        &format!(
            "{P}fn bump(p: &P) / mut(p) {{ p.x += 1 }}\n\
             fn main() {{\n\
             let b = Vec.new()\n\
             b.push(P(1))\n\
             for c in b[] {{ bump(c) }}\n\
             print(\"{{b[0].x}}\")\n}}\n"
        ),
        "2\n",
    );
}
