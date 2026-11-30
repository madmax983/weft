//! A reference to a copy value passes as the value at a call argument whose
//! parameter is not a reference (`unify_arg` in `weft-sema`). THIR records the
//! dereference (`adjust`), and the IR passes a copy. These tests guard the IR
//! engine on the forms that the AST compiler gets wrong: a native function
//! (`Vec.push`) and a parameter of a type parameter. The AST compiler is not
//! fixed: plan stage R4 removes it.
//!
//! Each program runs with the oracle on, under both fact pipelines, with no
//! fallback to the AST compiler.

#![allow(clippy::unwrap_used, clippy::expect_used, missing_docs)]

use weft_check::check_source;
use weft_interp::{run_main, Engine, RunOptions};
use weft_sema::{FactGen, Options};

/// Runs `fn main` of `src` on the IR engine with the oracle on, under both
/// fact pipelines. Each run must give `want` with no fallback.
fn ir_output(src: &str, want: &str) {
    for facts in [FactGen::Old, FactGen::Ir] {
        let c = check_source(
            "ref-to-copy.wf",
            src,
            Options {
                facts,
                ..Options::default()
            },
        );
        assert!(c.ok(), "{facts:?}: {:?}", c.diags);
        let out = run_main(
            &c,
            &RunOptions {
                engine: Engine::Ir,
                oracle: true,
                ..RunOptions::default()
            },
        )
        .unwrap_or_else(|e| panic!("{facts:?}: {e:?}"));
        assert_eq!(out.fallback, None, "{facts:?}: the IR engine must run it");
        assert_eq!(out.stdout, want, "{facts:?}");
    }
}

const P: &str = "struct P { x: u64 }\n";

/// The loop variable is `&P`. `push` stores a copy, so `into` keeps its values
/// after `from` goes away.
#[test]
fn a_loop_element_pushes_its_value() {
    ir_output(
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
    ir_output(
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

/// The copy is only for a parameter that is not a reference.
#[test]
fn a_reference_parameter_still_gets_the_reference() {
    ir_output(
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
