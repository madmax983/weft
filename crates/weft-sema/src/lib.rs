//! Semantic analysis for Weft: names, types, places, modes and effects.
//!
//! [`analyze`] collects items, resolves signatures, infers the effects of
//! functions that do not state them, and lowers every body to [`FnFacts`].
//! The checker in `weft-check` runs the rules on these facts.

pub mod analysis;
pub mod chain;
pub mod effects;
pub mod factgen;
pub mod fip;
pub mod ids;
pub mod infer;
pub mod irbuild;
pub mod program;
pub mod props;
pub mod roots;
mod rows;
pub mod thir;
pub mod types;

use weft_facts::FnFacts;
use weft_syntax::diag::Code;
use weft_syntax::diag::Diagnostic;
use weft_syntax::{parse_file, ParseError};

pub use factgen::{IrFacts, Scope};
pub use ids::{AdtId, EffectId, FnId, ModId};
pub use irbuild::scope::{Group, Groups};
pub use program::{FnSig, Program, TaskRun, Unit};
pub use weft_syntax::diag::{PRELUDE_UNIT, ROOT_UNIT};

/// The source of the standard prelude.
pub const PRELUDE_SRC: &str = include_str!("../../../std/prelude.wf");

/// Analysis options.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Options {
    /// The root unit is a library: it may not install root handlers.
    pub library: bool,
    /// The embedded profile: no `std.rt`, so `main` must handle every standard effect.
    pub no_runtime: bool,
    /// The construct groups that the `ir` pipeline checks (plan §2.6). A
    /// program that uses a group that is off is refused (W0708). The
    /// default is [`DEFAULT_GROUPS`].
    pub ir_groups: Groups,
}

/// The construct groups that are on by default (plan §2.6).
///
/// Stage F8 turns group A on, stage F10 turns group B (loops) on, stage F13
/// turns group C (closures and function values) on, stage F17 turns group D
/// (handlers) on, stage F19 turns group E (tasks) on, and stage F20 turns
/// group F (type parameters) on: each group is on.
pub const DEFAULT_GROUPS: Groups = Groups::of(Group::A)
    .with(Group::B)
    .with(Group::C)
    .with(Group::D)
    .with(Group::E)
    .with(Group::F);

impl Default for Options {
    /// A program that is not a library, with the standard runtime and the
    /// groups [`DEFAULT_GROUPS`] (each group is on).
    fn default() -> Self {
        Self {
            library: false,
            no_runtime: false,
            ir_groups: DEFAULT_GROUPS,
        }
    }
}

/// The words of file markers.
pub const MARKERS: [&str; 2] = ["library", "no-runtime"];

/// Returns each word of the file markers of a source text, with its byte
/// offset. A marker is a line comment `// weft: WORD ...`. Spaces and commas
/// separate the words.
pub fn marker_words(src: &str) -> Vec<(usize, &str)> {
    let mut out = Vec::new();
    let mut start = 0;
    for line in src.split_inclusive('\n') {
        let indent = line.len() - line.trim_start().len();
        if let Some(words) = line.trim_start().strip_prefix("// weft:") {
            let mut at = start + indent + "// weft:".len();
            for w in words.split_inclusive([' ', ',', '\t', '\r', '\n']) {
                let word = w.trim_end_matches([' ', ',', '\t', '\r', '\n']);
                if !word.is_empty() {
                    out.push((at, word));
                }
                at += w.len();
            }
        }
        start += line.len();
    }
    out
}

impl Options {
    /// Reads the file markers of a source text (see [`marker_words`]). The
    /// words are [`MARKERS`]. Other words have no effect.
    pub fn from_markers(src: &str) -> Self {
        let mut o = Self::default();
        for (_, w) in marker_words(src) {
            match w {
                "library" => o.library = true,
                "no-runtime" => o.no_runtime = true,
                _ => {}
            }
        }
        o
    }
}

/// Counts of the work of an analysis. A test can put a limit on them, as a
/// clock cannot be stable on a loaded machine.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Work {
    /// The steps of the item checks ([`program::Program::item_steps`]).
    pub item_steps: usize,
}

/// The facts of one body.
#[derive(Clone, Debug)]
pub struct BodyFacts {
    /// The function, or `None` for a test.
    pub func: Option<program::FnId>,
    /// The unit index of the body.
    pub unit: usize,
    /// The facts.
    pub facts: FnFacts,
    /// The effects that the body infers, also for a function that states its
    /// effects. They include the closures that the body makes.
    pub effects: program::EffectSig,
}

/// The declaration of one body: what the `ir` pipeline needs to know of a
/// body before it reads its code (plan stage R0i).
///
/// It comes from the program and the options, not from a lowering, so the
/// `ir` pipeline does not read the facts of the old lowering for it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BodyDecl {
    /// The function, or `None` for a test.
    pub func: Option<program::FnId>,
    /// The unit index of the body.
    pub unit: usize,
    /// The module of the body.
    pub module: program::ModId,
    /// The name of the body (`FnFacts::name`): the path of a function, or
    /// `test "name"`.
    pub name: String,
    /// The body is in a library (`library()`).
    pub library: bool,
    /// The runtime starts the body (`started()`): `main` and the tests of
    /// the root.
    pub started: bool,
    /// The body is `main` with no runtime (`no_runtime()`).
    pub no_runtime: bool,
}

/// The result of analysis.
#[derive(Clone, Debug)]
pub struct Analysis {
    /// The program.
    pub program: Program,
    /// The parallel chains of the units.
    pub chains: Vec<chain::Chains>,
    /// The final signatures, with inferred effects.
    pub sigs: Vec<FnSig>,
    /// The facts of every user body: the facts of the `ir` pipeline. Empty
    /// while [`Analysis::ir_facts`] holds them, and for a program that the
    /// `ir` pipeline refuses (W0708).
    pub bodies: Vec<BodyFacts>,
    /// The declaration of each body, in the order of [`Analysis::bodies`]
    /// (plan stage R0i).
    pub decls: Vec<BodyDecl>,
    /// Diagnostics from analysis (not from the checker).
    pub diags: Vec<Diagnostic>,
    /// The work of the analysis.
    pub work: Work,
    /// The THIR tables of each body, in the order of [`Analysis::decls`]
    /// (`docs/ir.md` 2.1). The type pass (`thir::typeck`) gives them.
    pub thir: Vec<thir::Tables>,
    /// The final types of the THIR tables, with the declarations of the
    /// program (`types::ir_ty_table`).
    pub thir_tys: weft_ir::TyTable,
    /// Why the declarations of the program have no final types. The type
    /// table then has no declarations.
    pub thir_decl_error: Option<types::IrTyError>,
    /// The scope of the program for the `ir` pipeline (plan §2.6). `analyze`
    /// always sets it.
    pub ir_scope: Option<Scope>,
    /// The facts and the diagnostics of the `ir` pipeline for a program that
    /// `weft_check::check_analysis` decides ([`Scope::pending`]). `None`
    /// when [`Analysis::bodies`] already holds them.
    pub ir_facts: Option<IrFacts>,
}

impl Analysis {
    /// The analysis with the facts, the diagnostics and the signatures of
    /// [`Analysis::ir_facts`], if it has them; else the analysis as it is.
    #[must_use]
    pub fn ir_view(mut self) -> Self {
        if let Some(ir) = self.ir_facts.take() {
            self.bodies = ir.bodies;
            self.diags = ir.diags;
            self.sigs = ir.sigs;
        }
        self
    }
}

/// Parses the prelude.
///
/// # Errors
///
/// Returns the parse error if `std/prelude.wf` does not parse. The tests
/// make sure that it parses.
pub fn prelude_unit() -> Result<Unit, ParseError> {
    Ok(Unit {
        name: "prelude".into(),
        file: parse_file(PRELUDE_SRC)?,
        is_std: true,
    })
}

/// Returns the unit index of a module: [`PRELUDE_UNIT`], [`ROOT_UNIT`], then
/// the dependencies.
fn unit_of(prog: &Program, m: program::ModId) -> usize {
    prog.mods[m].unit
}

/// The stack of the thread that runs analysis, the checker and the
/// interpreter ([`on_large_stack`]).
///
/// Sema, the checker and the interpreter walk the syntax tree with recursion.
/// The parser limits the depth of the tree, and `crates/weft-cli/tests/limits.rs`
/// shows that a 2 MiB stack is sufficient for the deepest tree that it accepts:
/// it runs each stage there with [`on_current_stack`]. The large stack is a
/// margin. The system only reserves this memory. It uses a page when the
/// recursion gets to it.
pub const STACK: usize = 256 * 1024 * 1024;

std::thread_local! {
    /// True on a thread that [`on_large_stack`] started.
    static LARGE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Runs `f` on a new thread with a [`STACK`] stack, and returns its result.
///
/// So a caller on a small stack can analyze, check and run the deepest
/// program that the parser accepts. On a thread that this function started,
/// `f` runs at once, with no new thread. If the system cannot start the
/// thread, `f` runs on the current thread. A panic of `f` continues in the
/// caller.
pub fn on_large_stack<T: Send>(f: impl Fn() -> T + Sync) -> T {
    if LARGE.with(std::cell::Cell::get) {
        return f();
    }
    std::thread::scope(|scope| {
        let worker = std::thread::Builder::new()
            .name("weft".into())
            .stack_size(STACK)
            .spawn_scoped(scope, || {
                LARGE.with(|l| l.set(true));
                f()
            });
        match worker {
            Ok(handle) => handle
                .join()
                .unwrap_or_else(|panic| std::panic::resume_unwind(panic)),
            Err(_) => f(),
        }
    })
}

/// Runs `f` and each call of [`on_large_stack`] in it on the current thread.
///
/// It is the path of [`on_large_stack`] when the system cannot start a
/// thread. A caller that has a large stack can use it, and a test uses it to
/// show that a small stack is sufficient ([`STACK`]).
pub fn on_current_stack<T>(f: impl FnOnce() -> T) -> T {
    /// Puts the mark of the thread back, also when `f` panics.
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            LARGE.with(|l| l.set(self.0));
        }
    }
    let _restore = Restore(LARGE.with(|l| l.replace(true)));
    f()
}

/// Analyzes the units. Unit [`PRELUDE_UNIT`] must be the prelude and unit
/// [`ROOT_UNIT`] the root. The analysis runs on a large stack
/// ([`on_large_stack`]).
///
/// The row inference ([`infer`]) gives a row to each function that does not
/// state its effects: the types read it. The `ir` pipeline infers the
/// signatures from its summaries, a fixpoint (`docs/ir.md` 6.8). If a row
/// there grows past the height of its lattice, the inference has a bug, and
/// the function gets W0706.
pub fn analyze(units: &[Unit], opts: Options) -> Analysis {
    on_large_stack(|| analyze_inner(units, opts, factgen::emit))
}

/// Analyzes the units as [`analyze`] does, with the fact generator `emit` in
/// the `ir` pipeline. A test hook (plan stage F1): a test can put a program in
/// scope with a fact generator of its own.
#[doc(hidden)]
pub fn analyze_with_emit(units: &[Unit], opts: Options, emit: factgen::Emit) -> Analysis {
    on_large_stack(|| analyze_inner(units, opts, emit))
}

fn analyze_inner(units: &[Unit], opts: Options, emit: factgen::Emit) -> Analysis {
    let expanded = chain::expand(units);
    let (units, chains) = match &expanded {
        Some((units, chains)) => (units.as_slice(), chains.clone()),
        None => (units, Vec::new()),
    };
    let (prog, mut diags) = program::Collector::collect(units, opts.library);
    // The diagnostics that the `ir` pipeline keeps (`docs/ir.md` 2.4).
    let mut kept = diags.clone();
    let mut sigs: Vec<FnSig> = prog.fns.iter().map(|f| f.sig.clone()).collect();
    let user_fns: Vec<FnId> = prog
        .fn_ids()
        .filter(|&i| !prog.fns[i].is_std && prog.fns[i].decl.body.is_some())
        .collect();
    // The rows of the functions that state none (`rows`).
    rows::infer_program(&prog, &mut sigs, &user_fns);
    let (mut thir_tys, thir_decl_error) = match types::ir_ty_table(&prog) {
        Ok(t) => (t, None),
        Err(e) => (weft_ir::TyTable::new(), Some(e)),
    };
    let mut thir = Vec::new();
    // The runtime starts `main` and the tests of the root (`started()`). With
    // no runtime, `main` handles every effect itself (`no_runtime()`).
    let main = match prog.lookup(prog.root, "main") {
        Some(program::ItemRef::Fn(m)) => Some(m),
        _ => None,
    };
    let decls = body_decls(&prog, &user_fns, main, opts);
    // The THIR tables and the diagnostics of `typeck` come from the type
    // pass (plan stage R2): the functions, then the tests.
    let funcs: Vec<Option<FnId>> = user_fns
        .iter()
        .map(|&f| Some(f))
        .chain(prog.tests.iter().map(|_| None))
        .collect();
    // The diagnostics of `typeck` are in the diagnostics of the analysis too:
    // the check of a program that the `ir` pipeline refuses (W0708) gives
    // them (`kept_diags`).
    for t in thir::typeck::check_bodies(&prog, &sigs, &funcs, false) {
        diags.extend(t.diags.iter().cloned());
        kept.extend(t.diags);
        thir.push(thir::record::build(&prog, &mut thir_tys, *t.rec, &[]));
    }
    // The `ir` pipeline checks W0118 (`factgen::checks`) and the `fip`
    // functions (`factgen::run`) with the signatures of its summaries.
    let work = Work {
        item_steps: prog.item_steps(),
    };
    let mut a = Analysis {
        program: prog,
        sigs,
        bodies: Vec::new(),
        decls,
        diags,
        work,
        thir,
        thir_tys,
        thir_decl_error,
        chains,
        ir_scope: None,
        ir_facts: None,
    };
    let (scope, ir) = factgen::run(&a, opts.ir_groups, emit, kept, opts.no_runtime);
    // A program that the `ir` pipeline checks only if it rejects it keeps
    // the facts of the `ir` pipeline apart (stage R0g):
    // `weft_check::check_analysis` decides.
    let pending = scope.pending.is_some();
    a.ir_scope = Some(scope);
    a.ir_facts = ir;
    if !pending {
        a = a.ir_view();
    }
    a
}

/// The declaration of each body: the functions `user_fns`, then the tests
/// (the order of [`Analysis::bodies`]). `main` is `main` of the root.
fn body_decls(
    prog: &Program,
    user_fns: &[FnId],
    main: Option<FnId>,
    opts: Options,
) -> Vec<BodyDecl> {
    let mut out = Vec::with_capacity(user_fns.len() + prog.tests.len());
    for &f in user_fns {
        let def = &prog.fns[f];
        let unit = unit_of(prog, def.module);
        let started = unit == ROOT_UNIT && main == Some(f);
        out.push(BodyDecl {
            func: Some(f),
            unit,
            module: def.module,
            name: def.path.clone(),
            library: opts.library || unit > ROOT_UNIT,
            started,
            no_runtime: started && opts.no_runtime,
        });
    }
    for t in &prog.tests {
        let unit = unit_of(prog, t.module);
        // A test is a harness: it can install root handlers, also in a
        // library (W0801).
        out.push(BodyDecl {
            func: None,
            unit,
            module: t.module,
            name: format!("test \"{}\"", t.name),
            library: false,
            started: unit == ROOT_UNIT,
            no_runtime: false,
        });
    }
    out
}

/// The diagnostics of the `fip` functions of `fns` (W1001 to W1004), with
/// the signatures `sigs`.
pub(crate) fn fip_diags(prog: &Program, sigs: &[FnSig], fns: &[FnId]) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for &f in fns {
        if prog.fns[f].decl.is_fip {
            let unit = unit_of(prog, prog.fns[f].module);
            out.extend(fip::check(prog, sigs, f).into_iter().map(|mut d| {
                d.unit = unit;
                d
            }));
        }
    }
    out
}

/// The codes of the checks of the old signatures.
///
/// Until plan stage R3, `analyze` ran these checks on the signatures of the
/// old inference: W0118 and the `fip` checks (`fip::check`, W1001 to W1004).
/// The `ir` pipeline gives its own from its signatures (`factgen::run`), so
/// `kept_diags` and `irbuild::reported` do not count these codes.
pub const OLD_INFERENCE_CODES: [Code; 5] = [
    Code::W0118,
    Code::W1001,
    Code::W1002,
    Code::W1003,
    Code::W1004,
];

/// The codes of the old lowering that the `ir` pipeline drops.
///
/// These are diagnostics of the old lowering and of its effect inference
/// (`docs/ir.md` 2.4): the fact generator of the IR gives its own, and its
/// effect inference gives W0701 and W0706 (`docs/ir.md` 6.8). W0303 stays: a
/// body with W0303 has no IR (`docs/ir.md` 5.36).
pub const IR_DROPS: [Code; 10] = [
    Code::W0204,
    Code::W0303,
    Code::W0313,
    Code::W0314,
    Code::W0315,
    Code::W0502,
    Code::W0701,
    Code::W0704,
    Code::W0706,
    Code::W0707,
];

/// The diagnostics of `diags` that the `ir` pipeline keeps.
///
/// These are the checks of `typeck` (`docs/ir.md` 2.4): no code of
/// [`IR_DROPS`] and of [`OLD_INFERENCE_CODES`]. The check of a program that
/// the `ir` pipeline refuses (W0708) gives these diagnostics.
#[must_use]
pub fn kept_diags(diags: &[Diagnostic]) -> Vec<Diagnostic> {
    typeck_only(diags)
        .into_iter()
        .filter(|d| !OLD_INFERENCE_CODES.contains(&d.code))
        .collect()
}

/// The diagnostics of the old lowering that the `ir` pipeline keeps: the
/// checks of `typeck` (`docs/ir.md` 2.4).
fn typeck_only(diags: &[Diagnostic]) -> Vec<Diagnostic> {
    diags
        .iter()
        .filter(|d| !IR_DROPS.contains(&d.code))
        .cloned()
        .collect()
}

/// Parses and analyzes one source text as the root unit, on a large stack
/// ([`on_large_stack`]).
///
/// # Errors
///
/// Returns W0001 if the source or the prelude does not parse.
pub fn analyze_source(src: &str, opts: Options) -> Result<Analysis, Diagnostic> {
    on_large_stack(|| parse_and_analyze(src, opts))
}

fn parse_and_analyze(src: &str, opts: Options) -> Result<Analysis, Diagnostic> {
    let prelude = prelude_unit().map_err(|e| {
        let mut d = Diagnostic::error(
            Code::W0001,
            format!("std/prelude.wf does not parse: {}", e.message),
            e.span,
        );
        d.unit = PRELUDE_UNIT;
        d
    })?;
    let file = parse_file(src).map_err(|e| {
        let mut d = Diagnostic::error(Code::W0001, e.message, e.span);
        d.unit = ROOT_UNIT;
        d
    })?;
    let units = vec![
        prelude,
        Unit {
            name: String::new(),
            file,
            is_std: false,
        },
    ];
    Ok(analyze(&units, opts))
}

#[cfg(test)]
mod tests;
