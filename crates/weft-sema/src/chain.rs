//! Parallel chains: `v.par_iter().map(f).for_each(g)` (ADR 0029).
//!
//! A chain is one expression: a source (`par_iter`, `par_chunks`), steps
//! (`map`) and a join (`for_each`, `collect`). This pass runs before the
//! collector and replaces each full chain with a block that uses only
//! constructs that the later stages have. The names in it have a `'`, so no
//! program can name them:
//!
//! ```text
//! { let size'0 = n                       // par_chunks(n) only
//!   let part'0 = v.par_iter'()
//!   let step'0.1 = f                     // a step that is not a closure or a name
//!   let (low'0, high'0) = part'0.split_mut(0)
//!   let (out'0, rest'0) = fan'(|| {
//!     let arg'0.0 = low'0.par_item'()     // low'0.par_chunks'(size'0) for a chunk
//!     let step'0.0 = |x| ..              // a closure literal: each branch has a copy
//!     let arg'0.1 = step'0.0(arg'0.0)
//!     [arg'0.1] },
//!     || { .. the same with high'0 .. })
//!   out'0.append(rest'0)                 // collect only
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
//! item. So `par_item'()` gives its element, and
//! `par_chunks'(size)` gives the chunk.
//!
//! The type pass gives the parameters of `step'X` the type of the local
//! `arg'X` ([`arg_of_step`]).
//!
//! A chain with no join, or with a step that this pass does not know, stays as
//! it is. Then the type pass reports the `par_iter` (W0115).

use weft_syntax::ast::{
    Arg, Block, Expr, ExprId, ExprKind, Ident, Item, ItemKind, Lit, PatId, Pattern, PatternKind,
    Span, Stmt, StmtKind, StrPart,
};

use weft_syntax::diag::{Diagnostic, Severity};

use crate::program::Unit;

/// The hidden name of the `fork` of a chain whose items give nothing.
pub const FAN: &str = "fan'";

/// The hidden name of the `fork` of a chain that gives a list.
pub const FAN_LIST: &str = "list'";

/// The method that gives the element of a `par_iter` item. Only a chain can
/// call it.
pub(crate) const ITEM: &str = "par_item";

/// The number of chains that can be one inside the closure of the other. Each
/// level makes two copies of the closures below it.
const DEPTH: usize = 4;

/// The mark after `par_iter` in a chain that is deeper than [`DEPTH`].
const DEEP: &str = "'deep";

/// Returns if the chain whose `fork` is call `e` gives a list (`collect`).
/// `None` if `e` is a `fork` of the program.
pub(crate) fn join_of(e: &Expr) -> Option<bool> {
    let ExprKind::Call { callee, .. } = &e.kind else {
        return None;
    };
    match &callee.kind {
        ExprKind::Name(id) if id.name == FAN => Some(false),
        ExprKind::Name(id) if id.name == FAN_LIST => Some(true),
        _ => None,
    }
}

/// Returns true if `name` is a slice of a chain that a branch captures: the
/// low or the high part.
pub(crate) fn is_part(name: &str) -> bool {
    name.starts_with("low'") || name.starts_with("high'")
}

/// The hidden local with the chunk size of the part with name `name`.
pub(crate) fn size_of_part(name: &str) -> Option<String> {
    let (_, id) = name.split_once('\'')?;
    Some(format!("size'{id}"))
}

/// The hidden local with the argument of step `name`, if `name` is a step.
pub(crate) fn arg_of_step(name: &str) -> Option<String> {
    name.strip_prefix("step'").map(|id| format!("arg'{id}"))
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
    matches!(name, "map" | "for_each" | "collect")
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

/// Finds the method calls of unit `unit` that belong to a chain.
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
                    if is_source(&method.name) || is_chain(e) {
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
/// [`expand`] makes for them.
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
const HIDDEN: [(&str, &str); 10] = [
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
];

/// The texts of a `fork`, and the texts of a chain.
const FORK: [(&str, &str); 6] = [
    ("a `fork` branch", "a step of a parallel chain"),
    ("`fork` performs", "a parallel chain performs"),
    ("`fork task`", "a step of a parallel chain"),
    ("fork task", "a step"),
    (
        "a shared-mutable reference is nonportable; split it into `@ uniq` parts first",
        "each item has its own task, so a step can change only its own item",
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
                .find(|c: char| !c.is_ascii_digit() && c != '.')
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

/// The parts of a chain.
struct Chain {
    /// The receiver of the source.
    from: Expr,
    /// The name of the source.
    source: Ident,
    /// The size of `par_chunks(n)`.
    size: Option<Expr>,
    /// The function of each `map`, with the name of the method.
    steps: Vec<(Ident, Expr)>,
    /// The name of the join: `for_each` (its function is the last step) or
    /// `collect`.
    join: Ident,
}

/// The one argument of a method call, or its trailing block.
fn one_arg(args: &[Arg], trailing: Option<&Expr>) -> bool {
    match (args, trailing) {
        ([a], None) => a.name.is_none(),
        ([], Some(_)) => true,
        _ => false,
    }
}

/// Returns true if `e` is a full chain.
fn is_chain(e: &Expr) -> bool {
    let mut e = e;
    let mut joined = false;
    loop {
        let ExprKind::MethodCall {
            receiver,
            method,
            args,
            trailing,
        } = &e.kind
        else {
            return false;
        };
        let one = one_arg(args, trailing.as_deref());
        let none = args.is_empty() && trailing.is_none();
        match method.name.as_str() {
            "for_each" if !joined && one => joined = true,
            "collect" if !joined && none => joined = true,
            "map" if joined && one => {}
            "par_iter" => return joined && none,
            "par_chunks" => return joined && one,
            _ => return false,
        }
        e = receiver;
    }
}

/// Takes the chain `e` apart. The caller knows that it is one ([`is_chain`]).
fn take(e: Expr) -> Option<Chain> {
    let mut e = e;
    let mut steps = Vec::new();
    let mut join = None;
    loop {
        let ExprKind::MethodCall {
            receiver,
            method,
            args,
            trailing,
        } = e.kind
        else {
            return None;
        };
        let arg = args.into_iter().next().map(|a| a.value);
        let arg = arg.or_else(|| trailing.map(|t| *t));
        match method.name.as_str() {
            "par_iter" | "par_chunks" => {
                steps.reverse();
                return Some(Chain {
                    from: *receiver,
                    source: method,
                    size: arg,
                    steps,
                    join: join?,
                });
            }
            "map" => steps.push((method, arg?)),
            _ => {
                if let Some(f) = arg {
                    steps.push((method.clone(), f));
                }
                join = Some(method);
            }
        }
        e = *receiver;
    }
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
        let whole = std::mem::replace(e, Expr::new(e.id, ExprKind::Lit(Lit::Unit), e.span));
        let deep = self.depth >= DEPTH;
        if deep {
            let mut whole = whole;
            mark_deep(&mut whole);
            *e = whole;
            return;
        }
        if let Some(mut c) = take(whole) {
            self.expr(&mut c.from);
            if let Some(n) = &mut c.size {
                self.expr(n);
            }
            self.depth += 1;
            for (_, f) in &mut c.steps {
                self.expr(f);
            }
            self.depth -= 1;
            *e = self.build(c, e.id, e.span);
        }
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
enum Step {
    /// A closure literal: each branch makes its own.
    Copy(Expr),
    /// A name in the scope of the chain: a function, or a local.
    Name(Expr),
}

/// The block expression `{ stmts }`.
const fn block_expr(id: ExprId, stmts: Vec<Stmt>, span: Span) -> Expr {
    Expr::new(id, ExprKind::Block(Block { stmts, span }), span)
}

impl Expand {
    fn name(&mut self, name: impl Into<String>, at: Span) -> Expr {
        self.node(ExprKind::Name(Ident::new(name, at)), at)
    }

    const fn node(&mut self, kind: ExprKind, at: Span) -> Expr {
        Expr::new(self.ids.next_expr(), kind, at)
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

    /// The block for chain `c`. The block gets the id and the span of the chain.
    fn build(&mut self, c: Chain, id: ExprId, span: Span) -> Expr {
        let n = self.chains;
        self.chains += 1;
        let (from_at, join_at) = (c.source.span, c.join.span);
        let collect = c.join.name == "collect";
        let mut out = Vec::new();
        let size = format!("size'{n}");
        let chunks = c.size.is_some();
        if let Some(x) = c.size {
            out.push(self.bind(&[&size], x));
        }
        let arg = chunks.then(|| self.name(&size, from_at));
        let part = self.method(c.from, &format!("{}'", c.source.name), arg, from_at);
        let part_name = format!("part'{n}");
        out.push(self.bind(&[&part_name], part));
        let mut steps = Vec::new();
        for (i, (_, f)) in c.steps.into_iter().enumerate() {
            steps.push(match f.kind {
                ExprKind::Closure { .. } => Step::Copy(f),
                ExprKind::Name(_) => Step::Name(f),
                _ => {
                    let (local, at) = (format!("step'{n}.{i}"), f.span);
                    out.push(self.bind(&[&local], f));
                    Step::Name(self.name(local, at))
                }
            });
        }
        let (low, high) = (format!("low'{n}"), format!("high'{n}"));
        let part = self.name(part_name, from_at);
        let zero = self.node(ExprKind::Lit(Lit::Int(0)), from_at);
        let split = self.method(part, "split_mut", Some(zero), from_at);
        out.push(self.bind(&[&low, &high], split));
        let mut branches = Vec::new();
        for side in [&low, &high] {
            let mut stmts = Vec::new();
            let from = self.name(side, from_at);
            let item = if chunks {
                let n = self.name(&size, from_at);
                self.method(from, "par_chunks'", Some(n), from_at)
            } else {
                self.method(from, "par_item'", None, from_at)
            };
            stmts.push(self.bind(&[&format!("arg'{n}.0")], item));
            for (i, s) in steps.iter().enumerate() {
                let (Step::Copy(f) | Step::Name(f)) = s;
                let mut f = f.clone();
                Fresh(&mut self.ids).expr(&mut f);
                let at = f.span;
                if matches!(s, Step::Copy(_)) {
                    let local = format!("step'{n}.{i}");
                    stmts.push(self.bind(&[&local], f));
                    f = self.name(local, at);
                }
                let arg = self.name(format!("arg'{n}.{i}"), at);
                let call = self.call(f, vec![arg], at);
                stmts.push(if collect || i + 1 < steps.len() {
                    self.bind(&[&format!("arg'{n}.{}", i + 1)], call)
                } else {
                    // The value of `for_each` goes away.
                    let pat = Pattern::new(self.ids.next_pat(), PatternKind::Wild(at));
                    let kind = StmtKind::Let {
                        pat,
                        ty: None,
                        init: Some(call),
                    };
                    Stmt { kind, span: at }
                });
            }
            if collect {
                let last = self.name(format!("arg'{n}.{}", steps.len()), join_at);
                let list = self.node(ExprKind::Array(vec![last]), join_at);
                stmts.push(Stmt {
                    kind: StmtKind::Expr(list),
                    span: join_at,
                });
            }
            let body_id = self.ids.next_expr();
            let body = block_expr(body_id, stmts, join_at);
            branches.push(self.node(
                ExprKind::Closure {
                    params: Vec::new(),
                    body: Box::new(body),
                },
                join_at,
            ));
        }
        let fan = self.name(if collect { FAN_LIST } else { FAN }, join_at);
        let fork = self.call(fan, branches, join_at);
        let (all, rest) = (format!("out'{n}"), format!("rest'{n}"));
        out.push(self.bind(&[&all, &rest], fork));
        if collect {
            let (a, r) = (self.name(&all, join_at), self.name(&rest, join_at));
            let append = self.method(a, "append", Some(r), join_at);
            let value = self.name(&all, join_at);
            for e in [append, value] {
                out.push(Stmt {
                    kind: StmtKind::Expr(e),
                    span: join_at,
                });
            }
        }
        block_expr(id, out, span)
    }
}
