//! The place fields with no value in lists and in `Rc` objects.
//!
//! A struct literal gives a place field (`cur: &u8 in self.buf[]`) no value:
//! `f.cur = &f.buf[0]` comes later. A `U` variable follows such a field in a
//! local (`super::vars`), and a read before the store is W0304. No variable
//! of a local follows the field when the struct goes into an element of a
//! list or into an `Rc` object. There, one variable for each field of each
//! definition stands for the field in all lists and all objects of the
//! component:
//!
//! - It has no value after a node that puts a struct with an empty field
//!   there (an *event*): `[mk()]`, `v.push(Box.new(mk()))`, `Rc.new(mk())`.
//! - Each read of the field in a list or in an object uses it
//!   ([`Holders::unset_vars`]), in the body or in code that the body calls.
//! - Code of a caller takes each field to have a value. So the end of a body
//!   that gives such a list or object to its caller uses it, and so does a
//!   call of a function value and a perform that gets one.
//! - A store to the field gives it a value only if the event is the only
//!   source of a struct of the definition, and puts one struct there one time.
//!   Else the store can go to another struct than the read.
//!
//! A component with no event has no such variable.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use weft_facts::{FnFacts, NodeId, Span, VarId, VarInfo, VarKind};
use weft_ir::{
    AggKind, BlockId, BodyId, BodyKind, Callee, DerefKind, LocalId, LocalKind, Operand, Place,
    Program, Proj, Rvalue, StmtKind, TempKind, TermKind, TyId, TyTable,
};

use super::alpha::{self, PlaceField, Roots};
use super::holders::Holders;
use super::nodes::{NodeTable, Phase, TERM};
use super::vars::{PartKind, Vars};
use crate::analysis::transfer::rvalue_operands;

/// An instruction: the body, the block and the statement index.
type At = (BodyId, BlockId, u32);

/// The tables that [`Unset::new`] reads and fills.
pub struct Parts<'a> {
    /// The IR.
    pub p: &'a Program,
    /// The types.
    pub tys: &'a mut TyTable,
    /// The facts of the component.
    pub facts: &'a mut FnFacts,
    /// The roots of the component.
    pub roots: &'a mut Roots,
    /// The variables of the component.
    pub vars: &'a Vars,
}

/// The facts of the variables of the place fields in lists and in objects,
/// for the nodes of the component.
#[derive(Clone, Debug, Default)]
pub struct Unset {
    /// The variable has no value after the instruction.
    events: Vec<(At, VarId)>,
    /// The instruction needs a value.
    needs: Vec<(At, VarId)>,
    /// The instruction gives the only struct a value.
    stores: Vec<(At, VarId)>,
}

/// The fields that an instruction or a body has, by the flag of
/// [`alpha::loose_fields`].
type Fields = BTreeSet<PlaceField>;

impl Parts<'_> {
    /// The place fields in lists and in objects that a value of type `t`
    /// owns, or that it reaches through one reference.
    fn loose(&mut self, t: TyId) -> Fields {
        let t = match self.tys.try_get(t) {
            Some(&weft_ir::Ty::Ref(x)) => x,
            _ => t,
        };
        alpha::loose_fields(self.tys, self.roots, t)
            .into_iter()
            .filter(|(_, loose)| *loose)
            .map(|(f, _)| f)
            .collect()
    }

    /// [`Parts::loose`] of a place of body `b`.
    fn loose_at(&mut self, b: BodyId, q: &Place) -> Fields {
        alpha::place_ty(self.p, self.tys, b, q).map_or_else(Fields::new, |t| self.loose(t))
    }

    /// [`Parts::loose`] of the operands `ops` of body `b`.
    fn loose_ops(&mut self, b: BodyId, ops: &[&Operand]) -> Fields {
        let mut out = Fields::new();
        for op in ops {
            if let Operand::Move(q) | Operand::Copy(q) = op {
                out.extend(self.loose_at(b, q));
            }
        }
        out
    }

    /// The place fields with no value in the operands `ops` of body `b`: the
    /// fields of a temporary that has a `U` variable. A struct in a named
    /// local uses its own `U` variables when it moves.
    fn empty_in(&mut self, b: BodyId, ops: &[&Operand]) -> Vec<PlaceField> {
        let mut out = Vec::new();
        for op in ops {
            let Operand::Move(q) = op else {
                continue;
            };
            let temp = q.proj.is_empty()
                && self
                    .p
                    .bodies
                    .get(b.index())
                    .and_then(|x| x.locals.get(q.local.index()))
                    .is_some_and(|d| matches!(d.kind, LocalKind::Temp(TempKind::Operand)));
            if !temp {
                continue;
            }
            for (kind, proj, _) in self.vars.parts_of(b, q.local) {
                if *kind != PartKind::U {
                    continue;
                }
                let at = Place {
                    local: q.local,
                    proj: proj.clone(),
                };
                if let Some(f) = field_of(self.p, self.tys, self.roots, b, &at) {
                    out.push(f);
                } else if let Some(t) = alpha::place_ty(self.p, self.tys, b, &at) {
                    // A place of a recursive type stands for the fields of
                    // more than one struct: no store gives all of them a
                    // value.
                    for (f, _) in alpha::loose_fields(self.tys, self.roots, t) {
                        out.extend([f, f]);
                    }
                }
            }
        }
        out
    }
}

/// The place field that `at` of body `b` names.
fn field_of(
    p: &Program,
    tys: &mut TyTable,
    roots: &Roots,
    b: BodyId,
    at: &Place,
) -> Option<PlaceField> {
    let (Proj::Field(f), base) = at.proj.split_last()? else {
        return None;
    };
    let base = Place {
        local: at.local,
        proj: base.to_vec(),
    };
    let t = alpha::place_ty(p, tys, b, &base)?;
    match tys.try_get(t) {
        Some(weft_ir::Ty::Adt(a, _)) => roots.field_place(*a, f.0).map(|_| (*a, f.0)),
        _ => None,
    }
}

/// True if `q` is in an element of a list or in an `Rc` object, or behind a
/// reference.
fn is_loose(q: &Place) -> bool {
    q.proj.iter().any(|x| {
        matches!(
            x,
            Proj::Index(_) | Proj::Elems | Proj::Deref(DerefKind::Rc | DerefKind::Ref)
        )
    })
}

/// The body whose nodes have the nodes of body `b`: a handled body and a
/// scope body are in the nodes of the body around them.
fn node_root(p: &Program, b: BodyId) -> BodyId {
    let mut at = b;
    for _ in 0..=p.bodies.len() {
        match p.bodies.get(at.index()).map(|x| (x.kind, x.parent)) {
            Some((BodyKind::Handled(_) | BodyKind::Scope(_), Some(up))) => at = up,
            _ => return at,
        }
    }
    at
}

/// What the instructions of a component do with the place fields in lists
/// and in objects.
#[derive(Default)]
struct Found {
    /// The structs with an empty field that go into a list or an object.
    events: Vec<(At, PlaceField)>,
    /// The instructions that need a value.
    needs: Vec<(At, PlaceField)>,
    /// The stores to a field in a list or in an object.
    stores: Vec<(At, PlaceField)>,
    /// The fields with another source: a parameter, or the result of code
    /// that is not in the component.
    others: Fields,
}

/// Reads the statements of body `b`.
fn statements(cx: &mut Parts<'_>, b: BodyId, found: &mut Found) {
    let p = cx.p;
    let Some(body) = p.bodies.get(b.index()) else {
        return;
    };
    for (i, blk) in body.blocks.iter().enumerate() {
        let block = BlockId(u32::try_from(i).unwrap_or(u32::MAX));
        for (j, s) in blk.stmts.iter().enumerate() {
            let at = (b, block, u32::try_from(j).unwrap_or(u32::MAX));
            let StmtKind::Assign(dest, rv) = &s.kind else {
                continue;
            };
            let ops = rvalue_operands(rv);
            if is_loose(dest) || matches!(rv, Rvalue::Aggregate(AggKind::Array | AggKind::Vec, _)) {
                let empty = cx.empty_in(b, &ops);
                found.events.extend(empty.into_iter().map(|f| (at, f)));
            }
            if is_loose(dest) {
                if let Some(f) = field_of(p, cx.tys, cx.roots, b, dest) {
                    let direct = !dest
                        .proj
                        .iter()
                        .any(|x| matches!(x, Proj::Deref(DerefKind::Ref)));
                    if direct {
                        found.stores.push((at, f));
                    }
                }
            }
            for op in ops {
                // A struct that leaves the list or the object.
                if let Operand::Move(q) = op {
                    if is_loose(q) {
                        let t = alpha::place_ty(p, cx.tys, b, q);
                        let all = t.map(|t| alpha::loose_fields(cx.tys, cx.roots, t));
                        let own = all.unwrap_or_default().into_iter().filter(|(_, x)| !x);
                        found.needs.extend(own.map(|(f, _)| (at, f)));
                    }
                }
            }
        }
    }
}

/// Reads the terminators of body `b`. With `gives`, the end of the body
/// gives the fields `gives` to its caller.
fn terminators(cx: &mut Parts<'_>, b: BodyId, gives: Option<&Fields>, found: &mut Found) {
    let p = cx.p;
    let Some(body) = p.bodies.get(b.index()) else {
        return;
    };
    for (i, blk) in body.blocks.iter().enumerate() {
        let at = (b, BlockId(u32::try_from(i).unwrap_or(u32::MAX)), TERM);
        let mut need = Fields::new();
        let mut dest = None;
        match &blk.term.kind {
            TermKind::Return => need.extend(gives.into_iter().flatten()),
            TermKind::Call {
                callee: Callee::Fn(f, _),
                args,
                dest: d,
                ..
            } => {
                let decl = p.fns.get(f.index());
                let ext = decl.is_some_and(|d| d.body.is_none() && d.intrinsic.is_none());
                let ret = alpha::place_ty(p, cx.tys, b, d);
                // A `U` variable follows the field in a `Box` of a local.
                let boxed = ret
                    .and_then(|t| cx.tys.lang(t))
                    .is_some_and(|(l, _)| l == weft_ir::ty::Lang::Box);
                let ops: Vec<&Operand> = args.iter().collect();
                let empty = if ext && !boxed {
                    cx.empty_in(b, &ops)
                } else {
                    Vec::new()
                };
                // Foreign code with a list or an object of the fields gives a
                // struct of that list or object (`Rc.clone(&r)`).
                let have = cx.loose_ops(b, &ops);
                if empty.is_empty() && !(ext && cx.loose_at(b, d).is_subset(&have)) {
                    dest = Some(d);
                }
                found.events.extend(empty.into_iter().map(|f| (at, f)));
            }
            TermKind::Call {
                callee: Callee::Value(_),
                args,
                dest: d,
                ..
            }
            | TermKind::Perform { args, dest: d, .. } => {
                let ops: Vec<&Operand> = args.iter().collect();
                need.extend(cx.loose_ops(b, &ops));
                dest = Some(d);
            }
            TermKind::Resume { arg, dest: d, .. } => {
                need.extend(cx.loose_ops(b, &[arg]));
                dest = Some(d);
            }
            TermKind::Join { dest: d, .. } | TermKind::Fork { dest: d, .. } => dest = Some(d),
            _ => {}
        }
        if let Some(d) = dest {
            let fs = cx.loose_at(b, d);
            found.others.extend(fs);
        }
        found.needs.extend(need.into_iter().map(|f| (at, f)));
    }
}

/// The fields in lists and in objects that body `b`, with nodes of its own,
/// has from its caller or gives back: through the parameters, the captures
/// and the result. For a clause, these are also the variables around it.
fn shared(cx: &mut Parts<'_>, comp: &[BodyId], b: BodyId) -> (Fields, Fields) {
    let p = cx.p;
    let Some(body) = p.bodies.get(b.index()) else {
        return (Fields::new(), Fields::new());
    };
    let mut from = Fields::new();
    let ty = |l: LocalId| body.locals.get(l.index()).map(|d| d.ty);
    for t in body.params.iter().filter_map(|&l| ty(l)) {
        from.extend(cx.loose(t));
    }
    if let Some((_, c)) = p.closure_of(b) {
        for cap in &c.captures {
            from.extend(cx.loose_at(c.maker, &cap.source));
        }
    }
    if matches!(body.kind, BodyKind::Clause(..)) {
        for &x in comp {
            if node_root(p, x) != b {
                continue;
            }
            let locals = p.bodies.get(x.index()).map(|x| x.locals.as_slice());
            for d in locals.unwrap_or_default() {
                if matches!(d.kind, LocalKind::Upvar(_)) {
                    from.extend(cx.loose(d.ty));
                }
            }
        }
    }
    let mut gives = from.clone();
    if let Some(t) = ty(body.ret) {
        gives.extend(cx.loose(t));
    }
    (from, gives)
}

impl Unset {
    /// Finds the events of the bodies `comp`, and gives `holders` the places
    /// of the fields and their variables.
    pub fn new(cx: &mut Parts<'_>, comp: &[BodyId], holders: &mut Holders) -> Self {
        let mut out = Self::default();
        if !cx.roots.has_place_fields() {
            return out;
        }
        let mut found = Found::default();
        for &b in comp {
            statements(cx, b, &mut found);
        }
        for &b in comp {
            let ends = if node_root(cx.p, b) == b {
                let (from, gives) = shared(cx, comp, b);
                if !matches!(
                    cx.p.bodies.get(b.index()).map(|x| x.kind),
                    Some(BodyKind::Clause(..))
                ) && cx.p.closure_of(b).is_none()
                {
                    found.others.extend(&from);
                }
                Some(gives)
            } else {
                None
            };
            terminators(cx, b, ends.as_ref(), &mut found);
        }
        if found.events.is_empty() {
            return out;
        }
        let mut vars: BTreeMap<PlaceField, VarId> = BTreeMap::new();
        for &((b, block, at), f) in &found.events {
            if vars.contains_key(&f) {
                continue;
            }
            let info = var_info(cx, (b, block, at), f);
            vars.insert(f, cx.facts.add_var(info));
        }
        place_vars(cx, comp, holders, &vars);
        let var = |(at, f): (At, PlaceField)| vars.get(&f).map(|&v| (at, v));
        let count = |f: PlaceField| found.events.iter().filter(|(_, g)| *g == f).count();
        let once = |f: PlaceField| {
            let at_root = found
                .events
                .iter()
                .any(|((b, ..), g)| *g == f && cx.p.closure_of(node_root(cx.p, *b)).is_none());
            count(f) == 1 && at_root && !found.others.contains(&f)
        };
        out.stores = found
            .stores
            .iter()
            .copied()
            .filter(|(_, f)| once(*f))
            .filter_map(var)
            .collect();
        out.events = found.events.iter().copied().filter_map(var).collect();
        out.needs = found.needs.iter().copied().filter_map(var).collect();
        out
    }

    /// Writes the facts, when the nodes of the component are complete.
    pub fn finish(self, facts: &mut FnFacts, table: &NodeTable) {
        if self.events.is_empty() {
            return;
        }
        let nodes = |(b, block, at): At| -> Vec<NodeId> {
            table
                .nodes_at(b, block, at)
                .filter(|(k, _)| matches!(k.phase, Phase::Main | Phase::Ret))
                .map(|(_, &n)| n)
                .collect()
        };
        let mut again: HashSet<VarId> = HashSet::new();
        for &(at, v) in &self.events {
            for n in nodes(at) {
                facts.unset_at.push((v, n));
                if in_cycle(facts, n) {
                    again.insert(v);
                }
            }
        }
        for &(at, v) in &self.needs {
            facts.uses.extend(nodes(at).into_iter().map(|n| (v, n)));
        }
        for &(at, v) in &self.stores {
            if !again.contains(&v) {
                let main = nodes(at).into_iter().map(|n| (v, n));
                facts.rebound_at.extend(main);
            }
        }
    }
}

/// The variable of field `f`: it has the name of the definition (`P.r`), as
/// a place of an `Rc` group. Its span is that of the event `at`.
fn var_info(cx: &Parts<'_>, (b, block, at): At, (a, f): PlaceField) -> VarInfo {
    let origin =
        cx.p.bodies
            .get(b.index())
            .and_then(|x| x.blocks.get(block.index()))
            .map(|x| {
                x.stmts
                    .get(at as usize)
                    .map_or(x.term.origin.span, |s| s.origin.span)
            })
            .unwrap_or_default();
    let decl = cx.tys.adts().get(a.index());
    let (name, ty) = decl.map_or_else(
        || (String::new(), String::new()),
        |d| match &d.kind {
            weft_ir::ty::AdtKind::Struct(fs) => fs.get(f as usize).map_or_else(
                || (d.name.clone(), String::new()),
                |x| (format!("{}.{}", d.name, x.name), cx.tys.show(x.ty)),
            ),
            _ => (d.name.clone(), String::new()),
        },
    );
    let span = Span {
        lo: origin.lo,
        hi: origin.hi,
    };
    VarInfo::plain(name, VarKind::Temp, span, ty)
}

/// Gives `holders` each place of the component that is a field of `vars` in
/// a list or in an object.
fn place_vars(
    cx: &mut Parts<'_>,
    comp: &[BodyId],
    holders: &mut Holders,
    vars: &BTreeMap<PlaceField, VarId>,
) {
    let mut slots = Vec::new();
    let mut inner: HashSet<TyId> = HashSet::new();
    for &b in comp {
        let Some(body) = cx.p.bodies.get(b.index()) else {
            continue;
        };
        for (i, d) in body.locals.iter().enumerate() {
            for t in alpha::rc_targets(cx.tys, d.ty) {
                if alpha::loose_fields(cx.tys, cx.roots, t).is_empty() {
                    continue;
                }
                if inner.insert(t) {
                    slots.extend(alpha::group_fields(cx.tys, cx.facts, cx.roots, t));
                }
            }
            if matches!(d.kind, LocalKind::Upvar(_) | LocalKind::CopyEnv(_)) {
                continue;
            }
            let l = LocalId(u32::try_from(i).unwrap_or(u32::MAX));
            slots.extend(alpha::element_fields(
                cx.p, cx.tys, cx.facts, cx.roots, b, l,
            ));
        }
    }
    slots.sort();
    slots.dedup();
    for s in slots {
        for (&f, &v) in vars {
            if s.field.is_none_or(|g| g == f) {
                holders.unset_field(s.at, v);
            }
        }
    }
}

/// True if a path of `cfg_edge` goes from node `n` back to `n`.
fn in_cycle(facts: &FnFacts, n: NodeId) -> bool {
    let mut next: HashMap<NodeId, Vec<NodeId>> = HashMap::new();
    for &(a, b) in &facts.cfg_edge {
        next.entry(a).or_default().push(b);
    }
    let mut seen = HashSet::new();
    let mut todo = next.get(&n).cloned().unwrap_or_default();
    while let Some(m) = todo.pop() {
        if m == n {
            return true;
        }
        if seen.insert(m) {
            todo.extend(next.get(&m).into_iter().flatten().copied());
        }
    }
    false
}
