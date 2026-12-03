//! The bounds of the effect inference of the `ir` pipeline
//! (`crate::analysis::callgraph`): [`SIG_PLACE_STEPS`], [`growth_limit`]
//! and [`not_converged`].
//!
//! Plan stage R3 removed the old effect inference, which lowered the bodies
//! again until no signature changed. The rows of a function that states none
//! come from the THIR tables (`crate::rows`), and the `ir` pipeline infers
//! the other parts of each summary itself (`crate::analysis`).

use weft_syntax::diag::{Code, Diagnostic};

use crate::program::{FnSig, Program};
use crate::{effects, unit_of};

/// The most steps of a `mut` place in an inferred row. Lowering cuts a
/// longer place to this length.
pub const SIG_PLACE_STEPS: u32 = 8;

/// Returns the most times that the row of `sig` can grow: the height of its
/// lattice. `steps` is the number of different steps in the places so far.
pub fn growth_limit(prog: &Program, sig: &FnSig, steps: usize) -> usize {
    let named = prog.effects.len() + effects::STD_EFFECTS.len();
    let roots = sig.params.len() + prog.adts.len();
    // The places of 0 to SIG_PLACE_STEPS steps under one root.
    let mut paths: usize = 0;
    let mut level: usize = 1;
    for _ in 0..=SIG_PLACE_STEPS {
        paths = paths.saturating_add(level);
        level = level.saturating_mul(steps);
    }
    named
        .saturating_add(sig.params.len())
        .saturating_add(roots.saturating_mul(paths))
}

/// W0706: the row of `f` did not reach a fixpoint.
pub(crate) fn not_converged(prog: &Program, f: usize) -> Diagnostic {
    let mut d = Diagnostic::error(
        Code::W0706,
        format!(
            "effect inference stopped before a fixpoint; the effects of `{}` can be incomplete",
            prog.fns[f].path
        ),
        prog.fns[f].decl.name.span,
    )
    .note("state the effects of this function, and report the program as a checker bug");
    d.unit = unit_of(prog, prog.fns[f].module);
    d
}
