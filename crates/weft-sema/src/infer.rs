//! Effect inference of the rows: a fixpoint over the signatures.
//!
//! A function that does not state its effects gets the effect row of its
//! body: its named effects and the function parameters whose effects it
//! passes through. The row of a body depends on the rows of the functions
//! that it calls, so the inference lowers bodies again until no row changes.
//! The types read the rows: the type of a function item as a value has the
//! row of the item (`body::expr`).
//!
//! A row only grows, and it is in a finite lattice (the effects of the
//! program and the parameters), so the inference always reaches a fixpoint.
//! Plan stage R3 removed the other inferred parts of a signature and the
//! `mut` places of a row: the `ir` pipeline infers them from its summaries
//! (`crate::analysis`). [`growth_limit`] and `not_converged` serve that
//! inference.
//!
//! A worklist holds the functions to lower. It starts with callees before
//! callers. When a row changes, only the functions whose bodies name that
//! function go back on the worklist.

use std::collections::{BTreeSet, HashMap};
use weft_syntax::diag::Code;

use weft_syntax::diag::Diagnostic;

use crate::body::Lowered;
use crate::program::{FnId, FnSig, Program};
use crate::{effects, unit_of};

/// The most steps of a `mut` place in an inferred row. Lowering cuts a
/// longer place to this length.
pub const SIG_PLACE_STEPS: u32 = 8;

/// The result of effect inference.
pub(crate) struct Inferred {
    /// The last lowering of each function, in the order of the input.
    pub lowered: Vec<Lowered>,
    /// The number of lowerings before the last ones.
    pub lowerings: usize,
    /// Empty: a row only grows in a finite lattice, so the inference always
    /// ends.
    pub diags: Vec<Diagnostic>,
}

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

/// Which bodies name which functions. A body reads the signature of a function
/// almost always through its name, so each call is an edge of the graph. The
/// last lowering of [`infer`] finds the other reads.
struct NameGraph {
    /// For each function, the open functions whose bodies name it.
    callers: Vec<Vec<usize>>,
    /// The position of each open function. A callee comes before its callers,
    /// except in a cycle.
    order: Vec<usize>,
}

impl NameGraph {
    fn new(prog: &Program, open: &[usize]) -> Self {
        let n = prog.fns.len();
        let mut by_name: HashMap<&str, Vec<usize>> = HashMap::new();
        for &g in open {
            by_name
                .entry(prog.fns[g].name.as_str())
                .or_default()
                .push(g);
        }
        let mut callees: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n];
        let mut callers: Vec<Vec<usize>> = vec![Vec::new(); n];
        for &f in open {
            let Some(body) = &prog.fns[f].decl.body else {
                continue;
            };
            // Each word of the printed body is a name or a part of a literal.
            let text = weft_syntax::pretty::pretty_block(body);
            let words = text
                .split(|c: char| !(c.is_alphanumeric() || c == '_'))
                .filter(|w| !w.is_empty());
            for w in words {
                for &g in by_name.get(w).map_or(&[][..], Vec::as_slice) {
                    if callees[f].insert(g) {
                        callers[g].push(f);
                    }
                }
            }
        }
        // A depth-first post-order puts callees first. The stack is explicit,
        // because a call chain can be long.
        let mut order = vec![usize::MAX; n];
        let mut seen = vec![false; n];
        let mut next = 0;
        for &s in open {
            if seen[s] {
                continue;
            }
            seen[s] = true;
            let mut stack: Vec<(usize, Vec<usize>)> =
                vec![(s, callees[s].iter().copied().collect())];
            while let Some((f, todo)) = stack.last_mut() {
                let f = *f;
                if let Some(g) = todo.pop() {
                    if !seen[g] {
                        seen[g] = true;
                        stack.push((g, callees[g].iter().copied().collect()));
                    }
                } else {
                    order[f] = next;
                    next += 1;
                    stack.pop();
                }
            }
        }
        Self { callers, order }
    }
}

/// Adds the row of `body` to the signature `sig` of a function that does
/// not state its effects. Returns true if the row grew.
fn grow_row(sig: &mut FnSig, body: &crate::program::EffectSig) -> bool {
    if sig.declared {
        return false;
    }
    let before = (sig.effects.named.len(), sig.effects.passthrough.len());
    sig.effects.named.extend(body.named.iter().cloned());
    sig.effects
        .passthrough
        .extend(body.passthrough.iter().copied());
    (sig.effects.named.len(), sig.effects.passthrough.len()) != before
}

/// Infers the row of each function in `fns` that does not state its
/// effects. Then it lowers each function of `fns` with the final
/// signatures. `lower` lowers one function.
pub(crate) fn infer(
    prog: &Program,
    sigs: &mut [FnSig],
    fns: &[FnId],
    lower: &dyn Fn(&[FnSig], FnId) -> Lowered,
) -> Inferred {
    let fns: Vec<usize> = fns.iter().map(|f| f.index()).collect();
    let graph = NameGraph::new(prog, &fns);
    let mut work: BTreeSet<(usize, usize)> = fns
        .iter()
        .filter(|&&f| !sigs[f].declared)
        .map(|&f| (graph.order[f], f))
        .collect();
    let mut lowerings = 0;
    loop {
        while let Some((_, f)) = work.pop_first() {
            lowerings += 1;
            let l = lower(sigs, FnId(f));
            if grow_row(&mut sigs[f], &l.effects) {
                work.extend(graph.callers[f].iter().map(|&g| (graph.order[g], g)));
            }
        }
        // The last lowering also shows if the rows are a fixpoint. A body
        // can read a signature that the name graph does not show: then the
        // rows grow, and each open function is lowered again.
        let lowered: Vec<Lowered> = fns.iter().map(|&f| lower(sigs, FnId(f))).collect();
        let mut grew = false;
        for (&f, l) in fns.iter().zip(&lowered) {
            grew |= grow_row(&mut sigs[f], &l.effects);
        }
        if !grew {
            return Inferred {
                lowered,
                lowerings,
                diags: Vec::new(),
            };
        }
        work.extend(
            fns.iter()
                .filter(|&&f| !sigs[f].declared)
                .map(|&f| (graph.order[f], f)),
        );
    }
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
