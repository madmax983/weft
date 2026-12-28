//! Parallel chains: `v.par_iter().map(f).for_each(g)` (ADR 0029).
//!
//! A chain is one expression: a source (`par_iter`, `par_chunks`), steps
//! (`map`, `zip`, `enumerate`) and a join (`for_each`, `collect`, `reduce`).
//! This pass runs before the collector and replaces each full chain with a
//! block that uses only constructs that the later stages have. The names in it
//! have a `'`, so no program can name them:
//!
//! ```text
//! { let size'0.0 = n                       // par_chunks(n) only
//!   let part'0.0 = v.par_iter'()           // one for each source
//!   let func'0.1 = f                       // a step that is not a closure or a name
//!   let (low'0.0, high'0.0) = part'0.0.split_mut(0)
//!   let (out'0, rest'0) = fan'(|| {
//!     let arg'0.0 = low'0.0.par_item'()    // low'0.0.par_chunks'(size'0.0) for a chunk
//!     let step'0.0 = |x| ..                // a closure literal: each branch has a copy
//!     let arg'0.1 = step'0.0(arg'0.0)
//!     [arg'0.1] },
//!     || { .. the same with high'0.0 .. })
//!   out'0.append(rest'0)                   // collect only
//!   out'0 }
//! ```
//!
//! **Why two branches.** Any two items are on two sides of some split of the
//! source. So a race of two items is a race of the two branches of a `fork`
//! over the two sides, for an unknown split point (ADR 0029, section 2). The
//! facts are those of the `fork`; no rule of the spec is new.
//!
//! **What runs.** `fan'` is a `fork` with a mark ([`weft_ir::Fan`]). The
//! interpreter does not run the two branches. It starts one task for each item:
//! a copy of the second branch, whose captured `high'` is the slice of this one
//! item. So `par_item'()` gives its element, and `par_chunks'(size)` gives the
//! chunk.
//!
//! **The other steps.** `zip` adds a source with a split of its own. `enumerate`
//! gives the hidden local `index'0`, which has the number of the item in each
//! task. `(a..b).par_iter()` is a chain over the list of the numbers.
//!
//! **`reduce(start, g)`.** First each item gives a list of one value, as
//! `collect`. Then a second mark, `tree'`, combines the pairs:
//!
//! ```text
//!   let (left'0, right'0) = tree'(|| [g(out'0.par_any'(), out'0.par_any'())], || .. the same ..)
//!   left'0.append(right'0)
//!   g(start'0, left'0.par_any'())
//! ```
//!
//! The interpreter starts one task for each pair of neighbours, level by level,
//! with a list of this pair as `out'0`. `g` can also run while the steps of
//! other items run (ADR 0029, section 4). So each branch of the first `fork`
//! has a call of `g` that does not run, for the facts.
//!
//! The type pass gives the parameters of `step'0.1+2` the types of the locals
//! `arg'0.1` and `arg'0.2` (`args_of_step`).
//!
//! A chain with no join, or with a step that this pass does not know, stays as
//! it is. Then the type pass reports the `par_iter` (W0115).

use weft_syntax::ast::{
    Arg, BinOp, Block, Expr, ExprId, ExprKind, Ident, Item, ItemKind, Lit, PatId, Pattern,
    PatternKind, Span, Stmt, StmtKind, StrPart,
};

use weft_ir::FanJoin;
use weft_syntax::diag::{Diagnostic, Severity};

use crate::program::Unit;

/// The hidden name of the `fork` of a chain whose items give nothing.
pub const FAN: &str = "fan'";

/// The hidden name of the `fork` of a chain that gives a list.
pub const FAN_LIST: &str = "list'";

/// The methods of the prelude that only the code of a chain can call: the
/// element of a `par_iter` item, the list of a range, and a value of a list.
pub(crate) fn is_hidden_method(name: &str) -> bool {
    matches!(name, "par_item" | "par_range" | "par_any")
}

/// The number of chains that can be one inside the closure of the other. Each
/// level makes two copies of the closures below it.
const DEPTH: usize = 4;

/// The mark after `par_iter` in a chain that is deeper than [`DEPTH`].
const DEEP: &str = "'deep";

/// The hidden name of the `fork` of the pairs of a `reduce`.
pub const FAN_TREE: &str = "tree'";

/// Returns how the machine joins the tasks of the chain whose `fork` is call
/// `e`. `None` if `e` is a `fork` of the program.
pub(crate) fn join_of(e: &Expr) -> Option<FanJoin> {
    let ExprKind::Call { callee, .. } = &e.kind else {
        return None;
    };
    match &callee.kind {
        ExprKind::Name(id) if id.name == FAN => Some(FanJoin::Unit),
        ExprKind::Name(id) if id.name == FAN_LIST => Some(FanJoin::List),
        ExprKind::Name(id) if id.name == FAN_TREE => Some(FanJoin::Tree),
        _ => None,
    }
}

/// Returns true if a branch of a chain with join `join` captures its work in the
/// local `name`: the low or the high part of a source, or the list of a
/// `reduce`.
pub(crate) fn is_part(name: &str, join: FanJoin) -> bool {
    match join {
        FanJoin::Tree => name.starts_with("out'"),
        _ => name.starts_with("low'") || name.starts_with("high'"),
    }
}

/// Returns true if `name` is the number of the item (`enumerate`).
pub(crate) fn is_index(name: &str) -> bool {
    name.starts_with("index'")
}

/// The hidden local with the chunk size of the part with name `name`.
pub(crate) fn size_of_part(name: &str) -> Option<String> {
    let (_, id) = name.split_once('\'')?;
    Some(format!("size'{id}"))
}

/// The hidden locals with the arguments of step `name`, if `name` is a step.
pub(crate) fn args_of_step(name: &str) -> Option<Vec<String>> {
    let (chain, args) = name.strip_prefix("step'")?.split_once('.')?;
    Some(args.split('+').map(|a| arg(chain, a)).collect())
}

/// The name of argument `a` of chain `chain`.
fn arg(chain: impl std::fmt::Display, a: impl std::fmt::Display) -> String {
    format!("arg'{chain}.{a}")
}

/// What the type pass must do with a method name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Name {
    /// The name as the program wrote it.
    Plain,
    /// A source of a full chain.
    Source,
    /// A source of a chain that is too deep.
    Deep,
}

/// Takes the mark of this pass off the method name `name`.
pub(crate) fn plain(name: &str) -> (&str, Name) {
    if let Some(n) = name.strip_suffix(DEEP) {
        return (n, Name::Deep);
    }
    name.strip_suffix('\'')
        .map_or((name, Name::Plain), |n| (n, Name::Source))
}

/// Returns true if `name` starts a chain.
pub(crate) fn is_source(name: &str) -> bool {
    matches!(name, "par_iter" | "par_chunks")
}

/// Returns true if a method call of `name` can be a part of a chain that
/// [`expand`] did not replace.
pub(crate) fn in_chain(name: &str) -> bool {
    is_source(plain(name).0) || is_step(name)
}

/// Returns true if `name` is a step or a join of a chain.
pub(crate) fn is_step(name: &str) -> bool {
    matches!(
        name,
        "map" | "zip" | "enumerate" | "for_each" | "collect" | "reduce"
    )
}

/// The chains of a unit, for the diagnostics.
#[derive(Clone, Debug, Default)]
pub struct Chains {
    /// The unit.
    unit: usize,
    /// The span of each chain.
    spans: Vec<Span>,
    /// The program splits a slice itself: then a text `v[..k]` can be a split of
    /// the program.
    splits: bool,
}

/// Replaces the chains of `units`, and gives the units and their chains. `None`
/// if there are none.
pub(crate) fn expand(units: &[Unit]) -> Option<(Vec<Unit>, Vec<Chains>)> {
    let mut chains = Vec::new();
    for (unit, u) in units.iter().enumerate().filter(|(_, u)| !u.is_std) {
        let found = find(&u.file.items, unit);
        chains.extend((!found.spans.is_empty()).then_some(found));
    }
    if chains.is_empty() {
        return None;
    }
    let mut out = units.to_vec();
    for c in &chains {
        let Some(u) = out.get_mut(c.unit) else {
            continue;
        };
        let mut ids = Ids::default();
        ids.items(&mut u.file.items);
        let mut pass = Expand {
            ids,
            chains: 0,
            depth: 0,
        };
        pass.items(&mut u.file.items);
    }
    Some((out, chains))
}

/// Finds the full chains of unit `unit`.
fn find(items: &[Item], unit: usize) -> Chains {
    use crate::irbuild::closure::{push_children, push_stmt, Node};
    let mut out = Chains {
        unit,
        ..Chains::default()
    };
    let mut stack: Vec<Node<'_>> = Vec::new();
    let mut todo: Vec<&Item> = items.iter().collect();
    while let Some(i) = todo.pop() {
        match &i.kind {
            ItemKind::Fn(f) => stack.extend(f.body.as_ref().map(Node::Block)),
            ItemKind::Test(t) => stack.push(Node::Block(&t.body)),
            ItemKind::Impl(b) => todo.extend(&b.items),
            ItemKind::Mod(m) => todo.extend(&m.items),
            _ => {}
        }
    }
    while let Some(n) = stack.pop() {
        match n {
            Node::Block(b) => stack.extend(b.stmts.iter().map(Node::Stmt)),
            Node::Stmt(s) => push_stmt(s, &mut stack),
            Node::Expr(e) => {
                if let ExprKind::MethodCall { method, .. } = &e.kind {
                    if is_chain(e) {
                        out.spans.push(e.span);
                    }
                    out.splits |= matches!(method.name.as_str(), "split_at" | "split_mut");
                }
                push_children(e, &mut stack);
            }
        }
    }
    out
}

/// Makes the diagnostics speak of the chains and not of the code that
/// `expand` makes for them.
///
/// The two branches of a chain give the same errors two times. A diagnostic
/// about a hidden name goes into a diagnostic of the same chain and code
/// class that has none, if there is one: it is a result of the same
/// mistake. Each diagnostic keeps the facts of those that go into it.
pub fn tidy(diags: &mut Vec<Diagnostic>, chains: &[Chains]) {
    if chains.is_empty() {
        return;
    }
    // Each diagnostic with its chain, and if it has a hidden name.
    let mut out: Vec<(Diagnostic, Option<Span>, bool)> = Vec::new();
    for mut d in std::mem::take(diags) {
        let Some(c) = chains.iter().find(|c| c.unit == d.unit) else {
            out.push((d, None, false));
            continue;
        };
        let inside = |s: &&Span| s.lo <= d.span.lo && d.span.hi <= s.hi;
        let chain = c
            .spans
            .iter()
            .filter(inside)
            .min_by_key(|s| s.hi - s.lo)
            .copied();
        let hidden =
            d.message.contains("step'") || HIDDEN.iter().any(|(n, _)| d.message.contains(n));
        d.message = clean(&d.message, c, chain.is_some());
        for n in &mut d.notes {
            n.text = clean(&n.text, c, chain.is_some());
        }
        out.push((d, chain, hidden));
    }
    let real: Vec<(usize, Option<Span>)> = out
        .iter()
        .filter(|(d, c, hidden)| c.is_some() && !hidden && d.severity == Severity::Error)
        .map(|(d, c, _)| (d.unit, *c))
        .collect();
    let (own, copies): (Vec<_>, Vec<_>) = out
        .into_iter()
        .partition(|(d, c, hidden)| !hidden || !real.contains(&(d.unit, *c)));
    let mut kept: Vec<(Diagnostic, Option<Span>)> = Vec::new();
    for (mut d, c, _) in own {
        let same = |(k, _): &&mut (Diagnostic, Option<Span>)| {
            (k.code, k.unit, k.span, &k.message, &k.notes)
                == (d.code, d.unit, d.span, &d.message, &d.notes)
        };
        if let Some((k, _)) = kept.iter_mut().find(same) {
            k.facts.append(&mut d.facts);
        } else {
            kept.push((d, c));
        }
    }
    for (mut d, c, _) in copies {
        let to = kept
            .iter_mut()
            .find(|(k, kc)| k.unit == d.unit && *kc == c && k.severity == Severity::Error);
        if let Some((k, _)) = to {
            k.facts.append(&mut d.facts);
        }
    }
    diags.extend(kept.into_iter().map(|(d, _)| d));
}

/// The hidden names, and what they are for the reader. A number follows each
/// name.
const HIDDEN: [(&str, &str); 20] = [
    ("range'", "the items"),
    ("index'", "the number of the item"),
    ("one'", "the results"),
    ("never'", "the chain"),
    ("ends'", "the values of `reduce`"),
    ("func'", "the step"),
    ("start'", "the start"),
    ("left'", "the results"),
    ("right'", "the results"),
    ("low'", "the items"),
    ("high'", "the items"),
    ("part'", "the items"),
    ("arg'", "the item"),
    ("size'", "the size of a chunk"),
    ("out'", "the results"),
    ("rest'", "the results"),
    ("step'", "the step"),
    ("fan'", "the chain"),
    ("list'", "the chain"),
    ("tree'", "the chain"),
];

/// The texts of a `fork`, and the texts of a chain.
const FORK: [(&str, &str); 6] = [
    ("a `fork` branch", "a step of a parallel chain"),
    ("`fork` performs", "a parallel chain performs"),
    ("`fork task`", "a step of a parallel chain"),
    ("fork task", "a step"),
    (
        "a shared-mutable reference is nonportable; split it into `@ uniq` parts first",
        "each item has its own task, so a step can change only its own item; `zip` gives it an item of another list",
    ),
    (
        "tasks that can run at the same time need separate footprints",
        "the items run at the same time, so each needs a footprint of its own",
    ),
];

/// Returns `text` with no hidden name of the chains `c`. `inside` is true for
/// a diagnostic in a chain: it does not name a `fork`.
fn clean(text: &str, c: &Chains, inside: bool) -> String {
    let mut out = text.to_string();
    for (name, shown) in HIDDEN {
        while let Some(at) = out.find(name) {
            let rest = &out[at + name.len()..];
            let n = rest
                .find(|c: char| !c.is_ascii_digit() && !matches!(c, '.' | '+'))
                .unwrap_or(rest.len());
            let (mut lo, mut hi) = (at, at + name.len() + n);
            if out[..lo].ends_with('`') && out[hi..].starts_with('`') {
                lo -= 1;
                hi += 1;
            }
            out.replace_range(lo..hi, shown);
        }
    }
    if inside {
        for (from, to) in FORK {
            out = out.replace(from, to);
        }
    }
    if !c.splits {
        out = out.replace("[..k]", "[]").replace("[k..]", "[]");
    }
    out
}

/// A walk that can change the expressions and the patterns of a tree. Each
/// method visits its parts unless the pass has its own.
trait Walk {
    fn expr(&mut self, e: &mut Expr);
    fn pat(&mut self, p: &mut Pattern);

    fn items(&mut self, items: &mut [Item]) {
        for i in items {
            match &mut i.kind {
                ItemKind::Fn(f) => {
                    if let Some(b) = &mut f.body {
                        self.block(b);
                    }
                }
                ItemKind::Test(t) => self.block(&mut t.body),
                ItemKind::Impl(b) => self.items(&mut b.items),
                ItemKind::Mod(m) => self.items(&mut m.items),
                _ => {}
            }
        }
    }

    fn block(&mut self, b: &mut Block) {
        for s in &mut b.stmts {
            self.stmt(s);
        }
    }

    fn stmt(&mut self, s: &mut Stmt) {
        match &mut s.kind {
            StmtKind::Let { pat, init, .. } => {
                self.pat(pat);
                if let Some(e) = init {
                    self.expr(e);
                }
            }
            StmtKind::Expr(e) | StmtKind::Assert(e) | StmtKind::Return(Some(e)) => self.expr(e),
            StmtKind::Assign { target, value, .. } => {
                self.expr(target);
                self.expr(value);
            }
            StmtKind::Return(None) | StmtKind::Break | StmtKind::Continue => {}
            StmtKind::While { cond, body } => {
                self.expr(cond);
                self.block(body);
            }
            StmtKind::For { pat, iter, body } => {
                self.pat(pat);
                self.expr(iter);
                self.block(body);
            }
            StmtKind::Loop(body) => self.block(body),
        }
    }

    fn pat_parts(&mut self, p: &mut Pattern) {
        match &mut p.kind {
            PatternKind::Tuple(ps, _) | PatternKind::Variant { fields: ps, .. } => {
                for q in ps {
                    self.pat(q);
                }
            }
            PatternKind::Bind(_) | PatternKind::Wild(_) | PatternKind::Lit(..) => {}
        }
    }

    fn args(&mut self, args: &mut [Arg], trailing: &mut Option<Box<Expr>>) {
        for a in args {
            self.expr(&mut a.value);
        }
        if let Some(t) = trailing {
            self.expr(t);
        }
    }

    fn parts(&mut self, e: &mut Expr) {
        match &mut e.kind {
            ExprKind::Lit(Lit::Str(parts)) => {
                for p in parts {
                    if let StrPart::Interp(x) = p {
                        self.expr(x);
                    }
                }
            }
            ExprKind::Lit(_) | ExprKind::Name(_) => {}
            ExprKind::Field { base, .. } => self.expr(base),
            ExprKind::Index { base, index } => {
                self.expr(base);
                if let Some(i) = index {
                    self.expr(i);
                }
            }
            ExprKind::Call {
                callee,
                args,
                trailing,
            } => {
                self.expr(callee);
                self.args(args, trailing);
            }
            ExprKind::MethodCall {
                receiver,
                args,
                trailing,
                ..
            } => {
                self.expr(receiver);
                self.args(args, trailing);
            }
            ExprKind::Unary { expr, .. } => self.expr(expr),
            ExprKind::Binary { lhs, rhs, .. } => {
                self.expr(lhs);
                self.expr(rhs);
            }
            ExprKind::Range { lo, hi } => {
                self.expr(lo);
                self.expr(hi);
            }
            ExprKind::Tuple(xs) | ExprKind::Array(xs) => {
                for x in xs {
                    self.expr(x);
                }
            }
            ExprKind::StructLit { fields, .. } => {
                for (_, x) in fields {
                    self.expr(x);
                }
            }
            ExprKind::Closure { body, .. } => self.expr(body),
            ExprKind::Block(b) | ExprKind::Scope { body: b, .. } => self.block(b),
            ExprKind::If { cond, then, else_ } => {
                self.expr(cond);
                self.block(then);
                if let Some(x) = else_ {
                    self.expr(x);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.expr(scrutinee);
                for a in arms {
                    self.pat(&mut a.pat);
                    self.expr(&mut a.body);
                }
            }
            ExprKind::Handle { clauses, body, .. } => {
                for c in clauses {
                    self.block(&mut c.body);
                }
                self.expr(body);
            }
        }
    }
}

/// The next free ids of a unit. As a walk, it makes them larger than each id
/// of the tree.
#[derive(Default)]
struct Ids {
    expr: u32,
    pat: u32,
}

impl Ids {
    const fn next_expr(&mut self) -> ExprId {
        let id = ExprId(self.expr);
        self.expr = self.expr.saturating_add(1);
        id
    }

    const fn next_pat(&mut self) -> PatId {
        let id = PatId(self.pat);
        self.pat = self.pat.saturating_add(1);
        id
    }
}

impl Walk for Ids {
    fn expr(&mut self, e: &mut Expr) {
        self.expr = self.expr.max(e.id.0.saturating_add(1));
        self.parts(e);
    }

    fn pat(&mut self, p: &mut Pattern) {
        self.pat = self.pat.max(p.id.0.saturating_add(1));
        self.pat_parts(p);
    }
}

/// Gives new ids to a copy of a tree.
struct Fresh<'a>(&'a mut Ids);

impl Walk for Fresh<'_> {
    fn expr(&mut self, e: &mut Expr) {
        e.id = self.0.next_expr();
        self.parts(e);
    }

    fn pat(&mut self, p: &mut Pattern) {
        p.id = self.0.next_pat();
        self.pat_parts(p);
    }
}

/// A source of a chain.
struct Source {
    /// The name of the method.
    at: Ident,
    /// The receiver.
    from: Expr,
    /// The size of `par_chunks(n)`.
    size: Option<Expr>,
}

/// A step of a chain.
enum Step {
    /// `map(f)`.
    Map(Expr),
    /// `zip(source)`.
    Zip(Source),
    /// `enumerate()`.
    Enumerate(Ident),
}

/// The join of a chain.
enum Join {
    ForEach(Expr),
    Collect,
    Reduce(Expr, Expr),
}

impl Step {
    /// Returns true if the arguments of the step run code before the tasks.
    fn runs_code(&self) -> bool {
        match self {
            Self::Map(f) => runs_code(f),
            Self::Zip(s) => {
                let from = match &s.from.kind {
                    ExprKind::Range { lo, hi } => runs_code(lo) || runs_code(hi),
                    _ => !is_fixed_place(&s.from),
                };
                from || s.size.as_ref().is_some_and(runs_code)
            }
            Self::Enumerate(_) => false,
        }
    }
}

impl Join {
    /// Returns true if the arguments of the join run code before the tasks.
    fn runs_code(&self) -> bool {
        match self {
            Self::ForEach(f) => runs_code(f),
            Self::Collect => false,
            Self::Reduce(start, g) => runs_code(start) || runs_code(g),
        }
    }
}

/// Returns false if `e` is a name, a literal or a closure literal: its
/// evaluation runs no code of the program. A string can have code in `{}`.
fn runs_code(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Lit(Lit::Str(parts)) => parts.iter().any(|p| matches!(p, StrPart::Interp { .. })),
        ExprKind::Name(_) | ExprKind::Lit(_) | ExprKind::Closure { .. } => false,
        _ => true,
    }
}

/// The parts of a chain.
struct Chain {
    source: Source,
    steps: Vec<Step>,
    join: Join,
    /// The location of the name of the join.
    join_at: Span,
}

/// The number of arguments of a method call, with its trailing block. `None` if
/// an argument has a name.
fn arity(args: &[Arg], trailing: Option<&Expr>) -> Option<usize> {
    args.iter()
        .all(|a| a.name.is_none())
        .then(|| args.len() + usize::from(trailing.is_some()))
}

/// What is wrong with the arguments of the step `name` of a chain, if anything.
pub(crate) fn step_error(
    name: &str,
    args: &[Arg],
    trailing: Option<&Expr>,
) -> Option<&'static str> {
    let n = arity(args, trailing);
    match name {
        "map" | "for_each" if n != Some(1) => {
            Some("this step of a parallel chain needs one function")
        }
        "enumerate" | "collect" if n != Some(0) => {
            Some("this step of a parallel chain has no arguments")
        }
        "reduce" if n != Some(2) => {
            Some("`reduce` needs a start value and a function: `reduce(0, |a, b| a + b)`")
        }
        "zip" if n != Some(1) || !args.iter().all(|a| is_full_source(&a.value)) => {
            Some("`zip` needs the start of another chain, such as `other.par_iter()`")
        }
        _ => None,
    }
}

/// Returns true if no code that runs later can change which place `e` is:
/// names, fields, and indexes that are literals.
fn is_fixed_place(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Name(_) => true,
        ExprKind::Field { base, .. } => is_fixed_place(base),
        ExprKind::Index { base, index } => {
            is_fixed_place(base)
                && index
                    .as_ref()
                    .is_none_or(|i| matches!(i.kind, ExprKind::Lit(_)))
        }
        _ => false,
    }
}

/// Returns true if `e` is a source.
pub(crate) fn is_full_source(e: &Expr) -> bool {
    let ExprKind::MethodCall {
        method,
        args,
        trailing,
        ..
    } = &e.kind
    else {
        return false;
    };
    let n = arity(args, trailing.as_deref());
    match method.name.as_str() {
        "par_iter" => n == Some(0),
        "par_chunks" => n == Some(1),
        _ => false,
    }
}

/// Returns true if `e` is a full chain.
fn is_chain(e: &Expr) -> bool {
    let mut e = e;
    let mut joined = false;
    while !is_full_source(e) {
        let ExprKind::MethodCall {
            receiver,
            method,
            args,
            trailing,
        } = &e.kind
        else {
            return false;
        };
        let n = arity(args, trailing.as_deref());
        match (method.name.as_str(), n, joined) {
            ("for_each", Some(1), false)
            | ("collect", Some(0), false)
            | ("reduce", Some(2), false) => joined = true,
            ("map", Some(1), true) | ("enumerate", Some(0), true) => {}
            ("zip", Some(1), true) if args.iter().any(|a| is_full_source(&a.value)) => {}
            _ => return false,
        }
        e = receiver;
    }
    joined
}

/// Takes the source `e` apart.
fn take_source(e: Expr) -> Option<Source> {
    let ExprKind::MethodCall {
        receiver,
        method,
        args,
        trailing,
    } = e.kind
    else {
        return None;
    };
    let size = args.into_iter().next().map(|a| a.value);
    Some(Source {
        at: method,
        from: *receiver,
        size: size.or_else(|| trailing.map(|t| *t)),
    })
}

/// Takes the chain `e` apart. The caller knows that it is one ([`is_chain`]).
fn take(e: Expr) -> Option<Chain> {
    let mut e = e;
    let mut steps = Vec::new();
    let mut join = None;
    while !is_full_source(&e) {
        let ExprKind::MethodCall {
            receiver,
            method,
            args,
            trailing,
        } = e.kind
        else {
            return None;
        };
        let args = args.into_iter().map(|a| a.value);
        let mut args = args.chain(trailing.map(|t| *t));
        match method.name.as_str() {
            "map" => steps.push(Step::Map(args.next()?)),
            "zip" => steps.push(Step::Zip(take_source(args.next()?)?)),
            "enumerate" => steps.push(Step::Enumerate(method)),
            "for_each" => join = Some((Join::ForEach(args.next()?), method.span)),
            "reduce" => join = Some((Join::Reduce(args.next()?, args.next()?), method.span)),
            _ => join = Some((Join::Collect, method.span)),
        }
        e = *receiver;
    }
    steps.reverse();
    let (join, join_at) = join?;
    Some(Chain {
        source: take_source(e)?,
        steps,
        join,
        join_at,
    })
}

/// The pass over one unit.
struct Expand {
    ids: Ids,
    /// The number of chains so far, for the hidden names.
    chains: u32,
    /// The number of chains whose closures the walk is in.
    depth: usize,
}

impl Walk for Expand {
    fn expr(&mut self, e: &mut Expr) {
        if !is_chain(e) {
            self.parts(e);
            return;
        }
        if self.depth >= DEPTH {
            mark_deep(e);
            return;
        }
        let whole = std::mem::replace(e, Expr::new(e.id, ExprKind::Lit(Lit::Unit), e.span));
        let Some(mut c) = take(whole) else {
            return;
        };
        self.source(&mut c.source);
        if let Join::Reduce(start, _) = &mut c.join {
            self.expr(start);
        }
        for s in &mut c.steps {
            if let Step::Zip(s) = s {
                self.source(s);
            }
        }
        self.depth += 1;
        for s in &mut c.steps {
            if let Step::Map(f) = s {
                self.expr(f);
            }
        }
        if let Join::ForEach(f) | Join::Reduce(_, f) = &mut c.join {
            self.expr(f);
        }
        self.depth -= 1;
        *e = self.build(c, e.id, e.span);
    }

    fn pat(&mut self, _: &mut Pattern) {}
}

/// Marks the source of chain `e` as too deep.
fn mark_deep(e: &mut Expr) {
    if let ExprKind::MethodCall {
        receiver, method, ..
    } = &mut e.kind
    {
        if is_source(&method.name) {
            method.name.push_str(DEEP);
        } else {
            mark_deep(receiver);
        }
    }
}

/// How a branch gets the function of a step.
enum Func {
    /// A closure literal: each branch makes its own.
    Copy(Expr),
    /// A name in the scope of the chain: a function, or a local.
    Name(Expr),
}

/// The block expression `{ stmts }`.
const fn block_expr(id: ExprId, stmts: Vec<Stmt>, span: Span) -> Expr {
    Expr::new(id, ExprKind::Block(Block { stmts, span }), span)
}

/// The expression statement `e`.
const fn stmt(e: Expr) -> Stmt {
    let span = e.span;
    Stmt {
        kind: StmtKind::Expr(e),
        span,
    }
}

/// What a branch does to its item, after the names of the chain are known.
enum Act {
    /// Takes the item of source `k`.
    Item { k: usize, chunk: bool, range: bool },
    /// Takes the number of the item.
    Index,
    /// Runs function `f` on all values.
    Run(Func),
}

/// The state of one branch: the statements, and the arguments of the next step.
struct Branch {
    /// The number of the chain.
    n: u32,
    stmts: Vec<Stmt>,
    /// The numbers of the locals `arg'n.k` that hold the values.
    args: Vec<u32>,
    /// The number of the next one.
    next: u32,
}

impl Expand {
    fn name(&mut self, name: impl Into<String>, at: Span) -> Expr {
        self.node(ExprKind::Name(Ident::new(name, at)), at)
    }

    const fn node(&mut self, kind: ExprKind, at: Span) -> Expr {
        Expr::new(self.ids.next_expr(), kind, at)
    }

    const fn int(&mut self, i: u64, at: Span) -> Expr {
        self.node(ExprKind::Lit(Lit::Int(i)), at)
    }

    fn method(&mut self, receiver: Expr, name: &str, arg: Option<Expr>, at: Span) -> Expr {
        let args = arg.map(|value| Arg { name: None, value });
        self.node(
            ExprKind::MethodCall {
                receiver: Box::new(receiver),
                method: Ident::new(name, at),
                args: args.into_iter().collect(),
                trailing: None,
            },
            at,
        )
    }

    fn call(&mut self, callee: Expr, args: Vec<Expr>, at: Span) -> Expr {
        let args = args.into_iter().map(|value| Arg { name: None, value });
        self.node(
            ExprKind::Call {
                callee: Box::new(callee),
                args: args.collect(),
                trailing: None,
            },
            at,
        )
    }

    /// `let name = init`, or `let (a, b) = init` for two names.
    fn bind(&mut self, names: &[&str], init: Expr) -> Stmt {
        let at = init.span;
        let mut pats: Vec<Pattern> = names
            .iter()
            .map(|n| {
                let kind = PatternKind::Bind(Ident::new(*n, at));
                Pattern::new(self.ids.next_pat(), kind)
            })
            .collect();
        let pat = match (pats.pop(), pats.is_empty()) {
            (Some(p), true) => p,
            (last, _) => {
                pats.extend(last);
                Pattern::new(self.ids.next_pat(), PatternKind::Tuple(pats, at))
            }
        };
        let kind = StmtKind::Let {
            pat,
            ty: None,
            init: Some(init),
        };
        Stmt { kind, span: at }
    }

    /// The function `f` of a step. A function that is neither a closure literal
    /// nor a name gets a hidden local before the split. A name gets one too if
    /// `later`: code of a later part of the chain can give the name a new value.
    fn func(&mut self, f: Expr, local: String, later: bool, out: &mut Vec<Stmt>) -> Func {
        match f.kind {
            ExprKind::Closure { .. } => Func::Copy(f),
            ExprKind::Name(_) if !later => Func::Name(f),
            _ => {
                let at = f.span;
                out.push(self.bind(&[&local], f));
                Func::Name(self.name(local, at))
            }
        }
    }

    /// `let arg'n.k = value`: a new value of branch `b`. Returns `k`.
    fn give(&mut self, b: &mut Branch, value: Expr) -> u32 {
        let k = b.next;
        b.next += 1;
        b.stmts.push(self.bind(&[&arg(b.n, k)], value));
        k
    }

    /// The call of `f` with the values of branch `b`.
    fn run(&mut self, b: &mut Branch, f: &Func) -> Expr {
        let (Func::Copy(e) | Func::Name(e)) = f;
        let mut callee = e.clone();
        Fresh(&mut self.ids).expr(&mut callee);
        let at = callee.span;
        if matches!(f, Func::Copy(_)) {
            let args: Vec<String> = b.args.iter().map(ToString::to_string).collect();
            let local = format!("step'{}.{}", b.n, args.join("+"));
            b.stmts.push(self.bind(&[&local], callee));
            callee = self.name(local, at);
        }
        let args = std::mem::take(&mut b.args);
        let args = args.into_iter().map(|k| self.name(arg(b.n, k), at));
        let args = args.collect();
        self.call(callee, args, at)
    }

    /// The call of `g` with two values of the list `list`.
    fn combine(&mut self, b: &mut Branch, g: &Func, list: &str, at: Span) -> Expr {
        for _ in 0..2 {
            let from = self.name(list, at);
            let value = self.method(from, "par_any'", None, at);
            let k = self.give(b, value);
            b.args.push(k);
        }
        self.run(b, g)
    }

    /// The closure `|| { stmts }`.
    fn closure(&mut self, stmts: Vec<Stmt>, at: Span) -> Expr {
        let body = block_expr(self.ids.next_expr(), stmts, at);
        self.node(
            ExprKind::Closure {
                params: Vec::new(),
                body: Box::new(body),
            },
            at,
        )
    }

    /// Binds the slice of source `s` and its two sides (source `k` of chain
    /// `n`).
    fn split(&mut self, s: Source, n: u32, k: usize, out: &mut Vec<Stmt>) -> Act {
        let at = s.at.span;
        let chunk = s.size.is_some();
        let size_runs_code = s.size.as_ref().is_some_and(runs_code);
        let size = format!("size'{n}.{k}");
        let mut range = false;
        let from = if let ExprKind::Range { lo, hi } = s.from.kind {
            range = true;
            let ends = self.node(ExprKind::Array(vec![*lo, *hi]), s.from.span);
            let list = self.method(ends, "par_range'", None, s.from.span);
            let local = format!("range'{n}.{k}");
            out.push(self.bind(&[&local], list));
            self.name(local, s.from.span)
        } else if matches!(
            s.from.kind,
            ExprKind::Call { .. }
                | ExprKind::MethodCall { .. }
                | ExprKind::Array(_)
                | ExprKind::Block(_)
        ) {
            // A new value lives to the end of the chain.
            let local = format!("range'{n}.{k}");
            let span = s.from.span;
            out.push(self.bind(&[&local], s.from));
            self.name(local, span)
        } else if size_runs_code && !is_fixed_place(&s.from) {
            // The place is found before the code of the size runs.
            let local = format!("range'{n}.{k}");
            let slice = self.method(s.from, "par_iter'", None, at);
            out.push(self.bind(&[&local], slice));
            self.name(local, at)
        } else {
            s.from
        };
        if let Some(x) = s.size {
            out.push(self.bind(&[&size], x));
        }
        let arg = chunk.then(|| self.name(&size, at));
        let part = self.method(from, &format!("{}'", s.at.name), arg, at);
        let local = format!("part'{n}.{k}");
        out.push(self.bind(&[&local], part));
        let part = self.name(local, at);
        let zero = self.int(0, at);
        let split = self.method(part, "split_mut", Some(zero), at);
        let sides = [format!("low'{n}.{k}"), format!("high'{n}.{k}")];
        out.push(self.bind(&[&sides[0], &sides[1]], split));
        Act::Item {
            k,
            chunk,
            range: range && !chunk,
        }
    }

    /// Runs `acts` on an item of the side `side` (`low` or `high`).
    fn acts(&mut self, b: &mut Branch, side: &str, acts: &[Act], at: Span) {
        for act in acts {
            let value = match act {
                Act::Item { k, chunk, range } => {
                    let from = self.name(format!("{side}'{}.{k}", b.n), at);
                    if *chunk {
                        let size = self.name(format!("size'{}.{k}", b.n), at);
                        self.method(from, "par_chunks'", Some(size), at)
                    } else {
                        let item = self.method(from, "par_item'", None, at);
                        if *range {
                            // The number, and not a reference to it.
                            let zero = self.int(0, at);
                            let kind = ExprKind::Binary {
                                op: BinOp::Add,
                                lhs: Box::new(item),
                                rhs: Box::new(zero),
                            };
                            self.node(kind, at)
                        } else {
                            item
                        }
                    }
                }
                Act::Index => {
                    let index = self.name(format!("index'{}", b.n), at);
                    let k = self.give(b, index);
                    b.args.insert(0, k);
                    continue;
                }
                Act::Run(f) => self.run(b, f),
            };
            let k = self.give(b, value);
            b.args.push(k);
        }
    }

    /// The block for chain `c`. The block gets the id and the span of the chain.
    fn build(&mut self, c: Chain, id: ExprId, span: Span) -> Expr {
        let n = self.chains;
        self.chains += 1;
        let (from_at, at) = (c.source.at.span, c.join_at);
        let mut out = Vec::new();
        let mut acts = vec![self.split(c.source, n, 0, &mut out)];
        let index = format!("index'{n}");
        let mut sources = 1;
        let steps_with_code = c.steps.iter().rposition(Step::runs_code);
        let last_code = if c.join.runs_code() {
            Some(c.steps.len())
        } else {
            steps_with_code
        };
        for (i, s) in c.steps.into_iter().enumerate() {
            let act = match s {
                Step::Map(f) => {
                    let later = last_code.is_some_and(|k| k > i);
                    Act::Run(self.func(f, format!("func'{n}.{i}"), later, &mut out))
                }
                Step::Zip(s) => {
                    sources += 1;
                    self.split(s, n, sources - 1, &mut out)
                }
                Step::Enumerate(m) => {
                    // The machine gives each task its number.
                    let part = self.name(format!("part'{n}.0"), m.span);
                    let some = self.method(part, "len", None, m.span);
                    out.push(self.bind(&[&index], some));
                    Act::Index
                }
            };
            acts.push(act);
        }
        let never = format!("never'{n}");
        let mut reduce = None;
        let join = match c.join {
            Join::ForEach(f) => Some(self.func(f, format!("func'{n}"), false, &mut out)),
            Join::Collect => None,
            Join::Reduce(start, g) => {
                out.push(self.bind(&[&format!("start'{n}")], start));
                let g = self.func(g, format!("func'{n}"), false, &mut out);
                let no = self.node(ExprKind::Lit(Lit::Bool(false)), at);
                out.push(self.bind(&[&never], no));
                reduce = Some(g);
                None
            }
        };
        let mut branches = Vec::new();
        for side in ["low", "high"] {
            let mut b = Branch {
                n,
                stmts: Vec::new(),
                args: Vec::new(),
                next: 0,
            };
            self.acts(&mut b, side, &acts, from_at);
            if let Some(f) = &join {
                let init = self.run(&mut b, f);
                // The value of `for_each` goes away.
                let span = init.span;
                let pat = Pattern::new(self.ids.next_pat(), PatternKind::Wild(span));
                let kind = StmtKind::Let {
                    pat,
                    ty: None,
                    init: Some(init),
                };
                b.stmts.push(Stmt { kind, span });
            } else {
                let args = std::mem::take(&mut b.args);
                let mut vals: Vec<Expr> = args.iter().map(|k| self.name(arg(n, k), at)).collect();
                let last = match (vals.pop(), vals.is_empty()) {
                    (Some(v), true) => v,
                    (last, _) => {
                        vals.extend(last);
                        self.node(ExprKind::Tuple(vals), at)
                    }
                };
                let list = self.node(ExprKind::Array(vec![last]), at);
                if let Some(g) = &reduce {
                    self.other_run(&mut b, g, list, &never, at);
                } else {
                    b.stmts.push(stmt(list));
                }
            }
            branches.push(self.closure(b.stmts, at));
        }
        let fan = self.name(if join.is_some() { FAN } else { FAN_LIST }, at);
        let fork = self.call(fan, branches, at);
        let (all, rest) = (format!("out'{n}"), format!("rest'{n}"));
        out.push(self.bind(&[&all, &rest], fork));
        if join.is_none() {
            let (a, r) = (self.name(&all, at), self.name(&rest, at));
            out.push(stmt(self.method(a, "append", Some(r), at)));
            let value = match reduce {
                Some(g) => self.tree(&g, n, at),
                None => self.name(&all, at),
            };
            out.push(stmt(value));
        }
        block_expr(id, out, span)
    }

    /// Ends branch `b` with `list`, and a call of `g` that does not run: another
    /// part of the tree can call `g` while the steps of this item run.
    fn other_run(&mut self, b: &mut Branch, g: &Func, list: Expr, never: &str, at: Span) {
        let one = format!("one'{}", b.n);
        b.stmts.push(self.bind(&[&one], list));
        let mut inner = Branch {
            n: b.n,
            stmts: Vec::new(),
            args: Vec::new(),
            next: b.next,
        };
        let value = self.combine(&mut inner, g, &one, at);
        let to = self.name(&one, at);
        let push = self.method(to, "push", Some(value), at);
        inner.stmts.push(stmt(push));
        let kind = ExprKind::If {
            cond: Box::new(self.name(never, at)),
            then: Block {
                stmts: inner.stmts,
                span: at,
            },
            else_: None,
        };
        b.stmts.push(stmt(self.node(kind, at)));
        b.stmts.push(stmt(self.name(one, at)));
    }

    /// The value of `reduce`: the tree of the pairs of `out'n`, with `start'n`
    /// in front of it.
    fn tree(&mut self, g: &Func, n: u32, at: Span) -> Expr {
        let new = || Branch {
            n,
            stmts: Vec::new(),
            args: Vec::new(),
            next: 0,
        };
        let all = format!("out'{n}");
        let mut branches = Vec::new();
        for _ in 0..2 {
            let mut b = new();
            let value = self.combine(&mut b, g, &all, at);
            let list = self.node(ExprKind::Array(vec![value]), at);
            b.stmts.push(stmt(list));
            branches.push(self.closure(b.stmts, at));
        }
        let fan = self.name(FAN_TREE, at);
        let fork = self.call(fan, branches, at);
        let (left, right) = (format!("left'{n}"), format!("right'{n}"));
        let mut b = new();
        b.stmts.push(self.bind(&[&left, &right], fork));
        let (l, r) = (self.name(&left, at), self.name(&right, at));
        b.stmts.push(stmt(self.method(l, "append", Some(r), at)));
        let start = self.name(format!("start'{n}"), at);
        // One list, so that the start value has the type of the items.
        let ends = format!("ends'{n}");
        let list = self.node(ExprKind::Array(vec![start]), at);
        b.stmts.push(self.bind(&[&ends], list));
        let (to, left) = (self.name(&ends, at), self.name(&left, at));
        b.stmts
            .push(stmt(self.method(to, "append", Some(left), at)));
        let value = self.combine(&mut b, g, &ends, at);
        b.stmts.push(stmt(value));
        let list = self.name(all, at);
        let len = self.method(list, "len", None, at);
        let zero = self.int(0, at);
        let cond = self.node(
            ExprKind::Binary {
                op: BinOp::Eq,
                lhs: Box::new(len),
                rhs: Box::new(zero),
            },
            at,
        );
        let start = self.name(format!("start'{n}"), at);
        let kind = ExprKind::If {
            cond: Box::new(cond),
            then: Block {
                stmts: vec![stmt(start)],
                span: at,
            },
            else_: Some(Box::new(block_expr(self.ids.next_expr(), b.stmts, at))),
        };
        self.node(kind, at)
    }

    /// Visits the receiver and the size of source `s`.
    fn source(&mut self, s: &mut Source) {
        self.expr(&mut s.from);
        if let Some(n) = &mut s.size {
            self.expr(n);
        }
    }
}
