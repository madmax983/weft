//! The call graph and the fixpoint of the summaries (`docs/ir.md` 6.6,
//! "Interprocedural order", and 6.8).
//!
//! The analysis of a body reads the summaries of the functions that it
//! calls. [`infer`] links each function body to each function body whose
//! summary it reads (a `Call` of a function item, an `on abort` function of
//! an `UnwindValue`, and a function item as a value; a closure is a part of
//! the component of its function, so its calls count too, stage F11; later
//! stages add clauses and tasks), and finds the strongly connected components
//! of that graph. It runs each component to a fixpoint, callees first:
//!
//! - the summary of each function of the component starts with its stated
//!   row (or an empty row) and empty inferred parts;
//! - each round runs the fact generator on one body of the component with
//!   the summaries of now, and projects its facts onto its interface
//!   (`super::summarize`); the inferred parts only grow (a join,
//!   [`Inferred::join`]);
//! - a worklist holds the functions to run: first each function, in
//!   post-order of the calls (callees first), then each caller in the
//!   component of a function whose summary grew (stage F8: a ring of 400
//!   functions took 400 passes over the ring);
//! - the fixpoint is an empty worklist. A component with one function that
//!   does not call itself needs one round.
//!
//! The parts are finite (places of at most `SIG_PLACE_STEPS` steps, the
//! effects of the program), so the iteration ends. W0706 is a guard: a row
//! that grows more often than the height of its lattice
//! (`crate::infer::growth_limit`) shows a bug. Then the iteration of that
//! component stops, and each function of it gets W0706.
//!
//! This fixpoint is the effect inference of the `ir` pipeline: it reads the
//! IR and needs no new lowering of a body. The facts of the last round of
//! each body are the facts of the body: the emit pass takes them
//! ([`Inference::facts`]).

use std::collections::{BTreeSet, HashMap};

use weft_facts::{FnFacts, StepKind};
use weft_ir::{BodyId, Callee, StmtKind, TermKind, UnwindAction};
use weft_syntax::diag::Diagnostic;

use super::sig::{self, Inferred};
use super::summary::{IRoot, Summaries, Summary};
use crate::factgen::{self, Unsupported};
use crate::irbuild::{Built, Outcome};
use crate::program::{EffectSig, FnSig};
use crate::Analysis;

/// The facts of one body and the diagnostics of its fact generation, or why
/// the fact generator does not support it.
pub type BodyOut = Result<(FnFacts, Vec<Diagnostic>), Unsupported>;

/// The result of the fixpoint.
#[derive(Clone, Debug, Default)]
pub struct Inference {
    /// The summary of each function of the IR, or why it has none.
    pub sums: Summaries,
    /// The `EffectSig` of each function of the program of the analysis
    /// whose summary comes from its body (`super::sig::to_effect_sig`).
    pub effects: Vec<(crate::FnId, EffectSig)>,
    /// W0706 for each function of a component whose fixpoint stopped.
    pub diags: Vec<Diagnostic>,
    /// The facts of the last round of each function body, by the index of
    /// the body in [`Analysis::bodies`]. They hold with the final summaries.
    pub facts: HashMap<usize, BodyOut>,
    /// The rounds of the fixpoint: the number of runs of the fact generator
    /// on a body.
    pub rounds: usize,
    /// The errors of the rules of plan stage R0z (Z1) that the analysis of
    /// a body that the fact generator does not support found before it
    /// stopped (`super::clause::note_error`), by the index of the body.
    pub later: HashMap<usize, Vec<Diagnostic>>,
    /// The errors of the rules of Z1 that the analysis of a body that the
    /// fact generator supports found in its last round, by the index of the
    /// body: apart from the diagnostics of the body.
    pub z1: HashMap<usize, Vec<Diagnostic>>,
    /// The run nodes of rule D, form 3 (plan stage R0z Q01,
    /// `super::clause::kept_nodes`) of a body that the fact generator
    /// supports, from its last round, by the index of the body.
    pub kept: HashMap<usize, Vec<super::clause::KeptNode>>,
    /// The functions whose published summary does not cover a change of
    /// their body (the verified summary check, `super::summary_check`),
    /// each with the reason: [`SUMMARY_GAP`] with the name of the function
    /// and the first such place. The scope of the program reads them
    /// (`crate::factgen`): the facts of a caller can miss a change.
    pub summary_gaps: Vec<(crate::FnId, String)>,
}

/// The reason of a program whose published summary does not cover a change
/// of the body of a function (the summary check, gap 3 of `docs/ir.md` 9.8).
pub const SUMMARY_GAP: &str =
    "the summary of a function does not cover a change of its body (the verified summary check, gap 3 of the proofs)";

/// One function whose summary comes from its body: a node of the graph.
struct Node {
    /// The function of the program of the analysis.
    sema: crate::FnId,
    /// The function of the IR.
    f: weft_ir::FnId,
    /// The index of the body in [`Analysis::bodies`].
    index: usize,
    /// The body of the IR.
    body: BodyId,
    /// The bodies of its component.
    comp: Vec<BodyId>,
    /// The nodes whose summaries it reads.
    callees: BTreeSet<usize>,
}

/// The strongly connected components of the graph `succ`, each one after
/// the components that it reaches (Tarjan, with an explicit stack: a call
/// chain can be long).
fn sccs(succ: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let n = succ.len();
    let mut index = vec![usize::MAX; n];
    let mut low = vec![0usize; n];
    let mut on = vec![false; n];
    let mut stack: Vec<usize> = Vec::new();
    let mut out = Vec::new();
    let mut next = 0usize;
    for s in 0..n {
        if index.get(s).copied() != Some(usize::MAX) {
            continue;
        }
        // (node, position of the next successor)
        let mut work: Vec<(usize, usize)> = vec![(s, 0)];
        while let Some(&mut (v, ref mut k)) = work.last_mut() {
            if *k == 0 && index.get(v).copied() == Some(usize::MAX) {
                if let Some(x) = index.get_mut(v) {
                    *x = next;
                }
                if let Some(x) = low.get_mut(v) {
                    *x = next;
                }
                next += 1;
                stack.push(v);
                if let Some(x) = on.get_mut(v) {
                    *x = true;
                }
            }
            let ws = succ.get(v).map_or(&[][..], Vec::as_slice);
            if let Some(&w) = ws.get(*k) {
                *k += 1;
                if index.get(w).copied() == Some(usize::MAX) {
                    work.push((w, 0));
                } else if on.get(w).copied().unwrap_or(false) {
                    let iw = index.get(w).copied().unwrap_or(0);
                    if let Some(x) = low.get_mut(v) {
                        *x = (*x).min(iw);
                    }
                }
                continue;
            }
            work.pop();
            let lv = low.get(v).copied().unwrap_or(0);
            if let Some(&(u, _)) = work.last() {
                if let Some(x) = low.get_mut(u) {
                    *x = (*x).min(lv);
                }
            }
            if lv == index.get(v).copied().unwrap_or(0) {
                let mut comp = Vec::new();
                while let Some(w) = stack.pop() {
                    if let Some(x) = on.get_mut(w) {
                        *x = false;
                    }
                    comp.push(w);
                    if w == v {
                        break;
                    }
                }
                comp.sort_unstable();
                out.push(comp);
            }
        }
    }
    out
}

/// The parts of a function with a stated row: the stated row, and the
/// parts that only its body gives from `body` (`raises`, `multi`, `drops`,
/// `holds`).
fn stated(
    sig: &FnSig,
    decl: &weft_ir::FnDecl,
    tys: &weft_ir::TyTable,
    body: &Inferred,
) -> Inferred {
    let mut out = Inferred::of_signature(sig, decl, tys);
    out.raises = body.raises;
    out.assert = body.assert;
    out.multi = body.multi;
    out.drops.clone_from(&body.drops);
    out.holds.clone_from(&body.holds);
    out.lost.clone_from(&body.lost);
    out.forks.clone_from(&body.forks);
    out.relocates.clone_from(&body.relocates);
    out.copied.clone_from(&body.copied);
    out.held_over.clone_from(&body.held_over);
    out.runs.clone_from(&body.runs);
    out.ret_fns.clone_from(&body.ret_fns);
    out.ret_unsure.clone_from(&body.ret_unsure);
    out.ret_places.clone_from(&body.ret_places);
    out.ret_linear = body.ret_linear;
    out.ret_many = body.ret_many;
    out.ret_given = body.ret_given;
    out.puts.clone_from(&body.puts);
    out.stale.clone_from(&body.stale);
    out.stale_again.clone_from(&body.stale_again);
    out.self_read.clone_from(&body.self_read);
    out.reads.clone_from(&body.reads);
    out.put_fns.clone_from(&body.put_fns);
    out.put_many = body.put_many;
    out.lends.clone_from(&body.lends);
    out.gives_frame = body.gives_frame;
    out.frame_held.clone_from(&body.frame_held);
    out.self_kept.clone_from(&body.self_kept);
    out.row_refs.clone_from(&body.row_refs);
    out.caller_muts = body.caller_muts;
    out.caller_reads = body.caller_reads;
    out.unknown_runs = body.unknown_runs;
    out.dups.clone_from(&body.dups);
    out.op_places.clone_from(&body.op_places);
    out.pins = body.pins;
    out.joins.clone_from(&body.joins);
    out.abort_joins.clone_from(&body.abort_joins);
    out.task_effects.clone_from(&body.task_effects);
    out.waits.clone_from(&body.waits);
    out.reentry.clone_from(&body.reentry);
    out.row_bounds.clone_from(&body.row_bounds);
    out.held_results.clone_from(&body.held_results);
    out.again.clone_from(&body.again);
    out.skips.clone_from(&body.skips);
    out.under_two.clone_from(&body.under_two);
    out.unordered.clone_from(&body.unordered);
    out.returns = body.returns;
    out.late.clone_from(&body.late);
    out.late_two.clone_from(&body.late_two);
    out.firsts.clone_from(&body.firsts);
    out.leads.clone_from(&body.leads);
    out.follows.clone_from(&body.follows);
    out.afters.clone_from(&body.afters);
    out.loose.clone_from(&body.loose);
    out
}

/// The summary of function `sema` with the parts `inf`.
///
/// # Errors
///
/// Returns the reason if a function with a stated row has a signature that
/// a summary cannot carry yet (`super::sig::from_signature`).
fn summary_of(
    a: &Analysis,
    tys: &weft_ir::TyTable,
    decl: &weft_ir::FnDecl,
    sema: crate::FnId,
    inf: &Inferred,
) -> Result<Summary, &'static str> {
    let sig = a
        .program
        .fns
        .get(sema.index())
        .map(|def| &def.sig)
        .ok_or("a call of a function with no signature")?;
    if sig.declared {
        let mut s = sig.clone();
        s.effects.raises = inf.raises;
        s.effects.multi = inf.multi;
        s.effects.drops = inf.drops.iter().map(|&j| j as usize).collect();
        s.effects.holds = inf.holds.iter().map(|&j| j as usize).collect();
        // The signature has no part for an `assert`: the body gives it.
        return sig::from_signature(&a.program, sema, &s, decl, tys, true).map(|mut sum| {
            if inf.assert {
                sum.aborts.insert(super::summary::Abort::Assert);
            }
            // The function values: the body gives them (stage F12).
            sum.runs.clone_from(&inf.runs);
            sum.lost.clone_from(&inf.lost);
            sum.ret.fns = inf.ret_fns.iter().cloned().collect();
            sum.ret.linear = inf.ret_linear;
            sum.ret.many = inf.ret_many;
            sum.ret.sure = inf.ret_sure();
            sum.ret.given = inf.ret_given;
            for p in &inf.ret_places {
                if !sum.ret.places.contains(p) {
                    sum.ret.places.push(p.clone());
                }
            }
            sig::put_parts(&mut sum, inf);
            sig::count_parts(&mut sum, inf);
            sum.gives_frame = inf.gives_frame;
            sum.frame_held = inf.frame_held.iter().cloned().collect();
            sum.self_kept = inf.self_kept.iter().cloned().collect();
            sum.row_refs.clone_from(&inf.row_refs);
            sum.caller_muts = inf.caller_muts;
            sum.caller_reads = inf.caller_reads;
            sum.unknown_runs = inf.unknown_runs;
            sum.dups = inf.dups.iter().copied().collect();
            sum.op_places.clone_from(&inf.op_places);
            sum.pins = inf.pins;
            sum.joins.clone_from(&inf.joins);
            sum.abort_joins.clone_from(&inf.abort_joins);
            sum.task_effects.clone_from(&inf.task_effects);
            sum.waits = sig::waits_part(inf);
            sum.forks.clone_from(&inf.forks);
            sum.relocates.clone_from(&inf.relocates);
            sum.copied.clone_from(&inf.copied);
            sum.held_over.clone_from(&inf.held_over);
            sum.reentry.clone_from(&inf.reentry);
            sum.row_bounds.clone_from(&inf.row_bounds);
            sum.held_results.clone_from(&inf.held_results);
            sum.only_self &= inf.runs.is_empty()
                && inf
                    .lends
                    .iter()
                    .all(|l| matches!(l.root, IRoot::Param(0) | IRoot::Held(0)));
            sum
        });
    }
    Ok(sig::build(&a.program, sig, decl, tys, inf))
}

/// The `EffectSig` of function `sema` with the parts `inf` and the summary
/// `sum`: a function with a stated row keeps its row and gets the parts that
/// its body gives.
fn effect_sig(a: &Analysis, sema: crate::FnId, inf: &Inferred, sum: &Summary) -> EffectSig {
    match a.program.fns.get(sema.index()).map(|def| &def.sig) {
        Some(sig) if sig.declared => EffectSig {
            muts: sig.effects.muts.clone(),
            named: sig.effects.named.clone(),
            passthrough: sig.effects.passthrough.clone(),
            raises: inf.raises,
            multi: inf.multi,
            drops: inf.drops.iter().map(|&j| j as usize).collect(),
            holds: inf.holds.iter().map(|&j| j as usize).collect(),
            // The part `pins` comes from the body (plan stage R0i: not from
            // the old inference).
            pins: inf.pins,
            task_effects: inf.task_effects.clone(),
            ..EffectSig::default()
        },
        _ => sig::to_effect_sig(&a.program, sum),
    }
}

/// Adds the steps of the places of `facts` to `steps`, as an inferred row
/// writes them (a side of a split is an element step).
fn add_steps(steps: &mut BTreeSet<weft_facts::Step>, facts: &FnFacts) {
    for p in &facts.places {
        steps.extend(p.steps.iter().map(|s| match s.kind {
            StepKind::Seg { .. } => weft_facts::Step {
                kind: StepKind::Elem,
                unstable: s.unstable,
            },
            _ => *s,
        }));
    }
}

/// The functions of the component `comp` in post-order of the calls inside
/// it: a callee comes before its callers, but on a cycle.
fn post_order(comp: &[usize], nodes: &[Node]) -> Vec<usize> {
    let inside: BTreeSet<usize> = comp.iter().copied().collect();
    let mut seen: BTreeSet<usize> = BTreeSet::new();
    let mut out = Vec::with_capacity(comp.len());
    for &root in comp {
        if !seen.insert(root) {
            continue;
        }
        let mut stack: Vec<(usize, Vec<usize>)> = vec![(root, callees_in(root, nodes, &inside))];
        while let Some((v, rest)) = stack.last_mut() {
            if let Some(w) = rest.pop() {
                if seen.insert(w) {
                    let next = callees_in(w, nodes, &inside);
                    stack.push((w, next));
                }
            } else {
                out.push(*v);
                stack.pop();
            }
        }
    }
    out
}

/// The callees of function `i` that are in the set `inside`.
fn callees_in(i: usize, nodes: &[Node], inside: &BTreeSet<usize>) -> Vec<usize> {
    nodes.get(i).map_or_else(Vec::new, |n| {
        n.callees
            .iter()
            .copied()
            .filter(|j| inside.contains(j))
            .collect()
    })
}

/// Runs the summaries of the functions of the IR `built` of the analysis `a`
/// to their fixpoint (see the module). `limit`, if given, is the most
/// growths of one row: a test can make the guard W0706 fire.
pub fn infer(a: &Analysis, built: &Built, limit: Option<usize>) -> Inference {
    super::transfer::clear_nested_once();
    super::reentry::clear_forms();
    let mut out = Inference::default();
    let tys = &built.tys;
    let prog = &a.program;
    let index_of: HashMap<crate::FnId, usize> = a
        .decls
        .iter()
        .enumerate()
        .filter_map(|(i, b)| b.func.map(|f| (f, i)))
        .collect();
    let mut nodes: Vec<Node> = Vec::new();
    let mut fns: Vec<(&crate::FnId, &weft_ir::FnId)> = built.fns.iter().collect();
    fns.sort();
    for (&sema, &f) in fns {
        let Some(decl) = built.program.fns.get(f.index()) else {
            continue;
        };
        if let Some(i) = decl.intrinsic {
            let sig = prog.fns.get(sema.index()).map(|d| &d.sig);
            out.sums.insert(f, Ok(sig::intrinsic(decl, sig, tys, i)));
            continue;
        }
        let entry =
            index_of
                .get(&sema)
                .and_then(|&i| match built.entries.get(i).map(|e| &e.outcome) {
                    Some(Outcome::Built(b)) => Some((i, *b)),
                    _ => None,
                });
        let Some((index, body)) = entry else {
            // An extern function, or a body with no IR (a type error,
            // W0303): the worst case of its declaration (stage R0b).
            out.sums
                .insert(f, sig::from_declaration(prog, sema, decl, tys));
            continue;
        };
        nodes.push(Node {
            sema,
            f,
            index,
            body,
            comp: factgen::component(built, body),
            callees: BTreeSet::new(),
        });
    }
    let by_fn: HashMap<weft_ir::FnId, usize> =
        nodes.iter().enumerate().map(|(i, n)| (n.f, i)).collect();
    for n in &mut nodes {
        for &b in &n.comp {
            let Some(body) = built.program.bodies.get(b.index()) else {
                continue;
            };
            for blk in &body.blocks {
                if let TermKind::Call {
                    callee: Callee::Fn(g, _),
                    ..
                } = &blk.term.kind
                {
                    if let Some(&j) = by_fn.get(g) {
                        n.callees.insert(j);
                    }
                }
                // The unwinder runs an `on abort` function on a cleanup
                // path: its summary applies there (stage F7). A function
                // item as a value can run at a call of a function value
                // (stage F11).
                for s in &blk.stmts {
                    match &s.kind {
                        StmtKind::UnwindValue(_, UnwindAction::OnAbort(g)) => {
                            if let Some(&j) = by_fn.get(g) {
                                n.callees.insert(j);
                            }
                        }
                        StmtKind::Assign(_, rv) => {
                            for op in super::transfer::rvalue_operands(rv) {
                                if let weft_ir::Operand::Const(weft_ir::Const::Fn(g, _)) = op {
                                    if let Some(&j) = by_fn.get(g) {
                                        n.callees.insert(j);
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
                if let TermKind::Call { args, callee, .. } = &blk.term.kind {
                    let value = match callee {
                        Callee::Value(op) => Some(op),
                        Callee::Fn(..) => None,
                    };
                    for op in args.iter().chain(value) {
                        if let weft_ir::Operand::Const(weft_ir::Const::Fn(g, _)) = op {
                            if let Some(&j) = by_fn.get(g) {
                                n.callees.insert(j);
                            }
                        }
                    }
                }
            }
        }
    }
    let succ: Vec<Vec<usize>> = nodes
        .iter()
        .map(|n| n.callees.iter().copied().collect())
        .collect();
    let mut inf: Vec<Inferred> = vec![Inferred::default(); nodes.len()];
    let mut ok = vec![true; nodes.len()];
    let mut steps: BTreeSet<weft_facts::Step> = BTreeSet::new();
    let mut rows: HashMap<usize, super::summary_check::Rows> = HashMap::new();
    for comp in sccs(&succ) {
        // The start: the stated row, or an empty row.
        for &i in &comp {
            let Some(n) = nodes.get(i) else { continue };
            let (Some(sig), Some(decl)) = (
                prog.fns.get(n.sema.index()).map(|def| &def.sig),
                built.program.fns.get(n.f.index()),
            ) else {
                continue;
            };
            let start = if sig.declared {
                stated(sig, decl, tys, &Inferred::default())
            } else {
                Inferred::default()
            };
            out.sums
                .insert(n.f, summary_of(a, tys, decl, n.sema, &start));
            if let Some(x) = inf.get_mut(i) {
                *x = start;
            }
        }
        // A worklist: a function runs again when a callee in the component
        // grows. The functions go in post-order of the calls (callees
        // first), so a growth goes around a cycle of calls in one pass (a
        // ring of 400 functions needs a few passes, not 400).
        let order = post_order(&comp, &nodes);
        let pos: HashMap<usize, usize> = order.iter().enumerate().map(|(p, &i)| (i, p)).collect();
        let mut callers: HashMap<usize, Vec<usize>> = HashMap::new();
        for &i in &comp {
            if let Some(n) = nodes.get(i) {
                for j in n.callees.iter().filter(|j| pos.contains_key(j)) {
                    callers.entry(*j).or_default().push(i);
                }
            }
        }
        let mut work: BTreeSet<usize> = (0..order.len()).collect();
        let mut failed_nodes: BTreeSet<usize> = BTreeSet::new();
        let mut growths: HashMap<usize, usize> = HashMap::new();
        let mut stopped = false;
        while let Some(p) = work.pop_first() {
            let Some(&i) = order.get(p) else { continue };
            let mut grew = false;
            {
                if failed_nodes.contains(&i) {
                    continue;
                }
                let Some(n) = nodes.get(i) else { continue };
                let (Some(sig), Some(decl), Some(bd)) = (
                    prog.fns.get(n.sema.index()).map(|def| &def.sig),
                    built.program.fns.get(n.f.index()),
                    a.decls.get(n.index),
                ) else {
                    continue;
                };
                out.rounds += 1;
                let mut facts = factgen::seed(bd);
                let _ = super::clause::take_errors();
                super::reentry::clear_notes();
                let run = factgen::emit_parts(a, built, &out.sums, n.index, n.body, &mut facts);
                let errors = super::clause::take_errors();
                let kept = super::clause::take_kept();
                match run {
                    Ok(e) => {
                        let diags = e.diags;
                        out.z1.insert(n.index, errors);
                        out.kept.insert(n.index, kept);
                        // A caller can apply the summary of a closure that
                        // the function gives back (stage F12).
                        for (c, s) in &e.closures {
                            out.sums.insert_closure(*c, s.clone());
                        }
                        let body = super::summarize::summarize(
                            &built.program,
                            tys,
                            &out.sums,
                            &facts,
                            &e.roots,
                            &n.comp,
                            n.body,
                            sig,
                            e.entry_nodes,
                            &e.aborts,
                            &super::summarize::FnParts {
                                self_kept: &e.self_kept,
                                caller_kept: &e.caller_kept,
                                made_kept: &[],
                                runs: &e.runs,
                                returns: &e.returns,
                                stale: &e.stale,
                                stale_again: &e.stale_again,
                                self_read: &e.self_read,
                                code_multi: e.code_multi,
                                code_unknown: e.code_unknown,
                                dup_args: &e.dup_args,
                                op_places: &e.op_places,
                                caller_muts: e.caller_muts,
                                caller_reads: e.caller_reads,
                                made: e.made.as_ref(),
                                run_nodes: &[],
                                run_multi: &[],
                                rebind_nodes: &[],
                                lends: &e.own_lends,
                                cap_performs: &[],
                                cap_callers: &[],
                                cap_given: &e.cap_given,
                                row_only_at: &e.row_only_at,
                                row_muts_at: &e.row_muts_at,
                                perform_sites: &e.perform_sites,
                                joins: &e.joins,
                                abort_joins: &e.abort_joins,
                                then_runs: &e.then_runs,
                                before_runs: &e.before_runs,
                                task_hows: &e.task_hows,
                                during: &e.run_during,
                                maker_uses: &[],
                                code_opaque: &e.code_opaque,
                                task_effects: &e.task_effects,
                                waits: &e.waits,
                            },
                        );
                        // The rows of the summary check (gap 3): the
                        // check runs after the fixpoint, on the facts of
                        // the last round.
                        rows.insert(
                            i,
                            super::summary_check::body_rows(
                                &facts,
                                &e.roots,
                                n.body,
                                e.entry_nodes,
                                &e.value_lends,
                            ),
                        );
                        let mut body = body;
                        body.drops.clone_from(&e.drops);
                        super::tasks::set_turns(&mut body.runs, &e.turns);
                        body.holds.clone_from(&e.holds);
                        body.lost.clone_from(&e.lost);
                        body.forks.clone_from(&e.forks);
                        body.relocates.clone_from(&e.relocates);
                        body.copied.clone_from(&e.copied);
                        body.held_over.clone_from(&e.held_over);
                        body.row_refs.clone_from(&e.row_refs);
                        // The re-entrant parameters that the self forms of
                        // this function gave (plan stage R0z C10).
                        body.reentry = super::reentry::take_reentry(n.f);
                        body.row_bounds.clone_from(&e.row_bounds);
                        body.held_results.clone_from(&e.held_results);
                        add_steps(&mut steps, &facts);
                        let new = if sig.declared {
                            stated(sig, decl, tys, &body)
                        } else {
                            body
                        };
                        let Some(cur) = inf.get_mut(i) else { continue };
                        if cur.join(&new) {
                            grew = true;
                            let g = growths.entry(i).or_insert(0);
                            *g += 1;
                            let most = crate::infer::growth_limit(prog, sig, steps.len())
                                .min(limit.unwrap_or(usize::MAX));
                            if *g > most {
                                stopped = true;
                            }
                            out.sums.insert(n.f, summary_of(a, tys, decl, n.sema, cur));
                        }
                        out.facts.insert(n.index, Ok((facts, diags)));
                    }
                    Err(u) => {
                        rows.remove(&i);
                        failed_nodes.insert(i);
                        if let Some(x) = ok.get_mut(i) {
                            *x = false;
                        }
                        grew = true;
                        // The program goes to the old pipeline for this
                        // body. Its callers get the worst case of its
                        // declaration (stage R0b): so the note of the
                        // fallback names the reason of this body, not a
                        // call of it.
                        out.sums
                            .insert(n.f, sig::from_declaration(prog, n.sema, decl, tys));
                        out.facts.insert(n.index, Err(u));
                        out.later.insert(n.index, errors);
                        out.kept.remove(&n.index);
                    }
                }
            }
            if grew {
                for c in callers.get(&i).into_iter().flatten() {
                    if let Some(&cp) = pos.get(c) {
                        work.insert(cp);
                    }
                }
            }
            if stopped {
                for &i in &comp {
                    if let Some(n) = nodes.get(i) {
                        out.diags
                            .push(crate::infer::not_converged(prog, n.sema.index()));
                        // The facts of the last round do not hold with the
                        // summaries of now.
                        out.facts.remove(&n.index);
                        out.kept.remove(&n.index);
                    }
                }
                break;
            }
        }
    }
    // The summary check (gap 3): the published summary of each function
    // covers each change of the facts of its last round.
    for (i, n) in nodes.iter().enumerate() {
        let (Some(r), Ok(sum), Some(Ok(_)), Some(true)) = (
            rows.remove(&i),
            out.sums.get(n.f),
            out.facts.get(&n.index),
            ok.get(i),
        ) else {
            continue;
        };
        if let Err(text) = super::summary_check::check(r, sum) {
            let name = prog
                .fns
                .get(n.sema.index())
                .map_or_else(String::new, |d| d.name.clone());
            out.summary_gaps
                .push((n.sema, format!("{SUMMARY_GAP} (`{name}`: {text})")));
        }
    }
    for (i, n) in nodes.iter().enumerate() {
        let (Ok(sum), Some(x), Some(true)) = (out.sums.get(n.f), inf.get(i), ok.get(i)) else {
            continue;
        };
        out.effects.push((n.sema, effect_sig(a, n.sema, x, sum)));
    }
    // R-SELF-ESCAPE of plan stage R0z C10: a function item with a
    // re-entrant parameter runs only at a direct call, which checks its
    // values. Each use of it as a value notes the reason of main.
    let reentrant: BTreeSet<weft_ir::FnId> = nodes
        .iter()
        .zip(&inf)
        .filter(|(_, x)| !x.reentry.is_empty())
        .map(|(n, _)| n.f)
        .collect();
    super::reentry::escape_scan(&built.program, &reentrant);
    out
}
