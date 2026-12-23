//! The effect names of the checker (track P, "The effect names and the
//! input flags as built" in `docs/plan/core-ir.md` 6).
//!
//! The facts give each effect as a name (`String`): `declared_effect(E)`,
//! `escapes_at(P, E)`, `std_effect(E)`, `handler(H, E)`,
//! `clause_performs(H, E)` and the facts of W0705. The spec compares effects
//! by their names. The row checks of `eff_rows` compare numbers.
//!
//! [`Names`] gives each name a number: the index of the name in a list of
//! distinct names (`reps`). [`names_of`] sorts all the names once by their
//! UTF-8 bytes (`sorted::sort_index`). Equal names are next to each other
//! in the sort, so one pass gives the distinct names and the number of each
//! name. The names of `reps` are in a strict order, so they are distinct.
//! So two numbers are equal exactly when their names are equal
//! (`lemma_match`). The cost does not depend on hashes of the names: many
//! names with equal hashes do not make the work grow with their square.
//!
//! [`effect_rules`] gives the decisions of the rules of the effect names,
//! with exact postconditions on the facts `EffTables`:
//!
//! - W0702 `unauthorized_effect(P, E)` and W0805 `unhandled_effect(P, E)`,
//!   W0803 `embedded_effect(P, E)`: the row checks of `eff_rows` on the
//!   numbers of the names (`row_outside`, `started_check`);
//! - W0705 `arg_effect_outside(P, I, E)` and `flow_effect_outside(P, K, E)`:
//!   the facts of the performs that the allowed facts do not have, with an
//!   sorted index of the keys `(P, I, E)`;
//! - W0801 `root_handler_in_lib(H)` and W0802 `sim_in_lib(P)`.
//!
//! The result also has the rows of numbers of W0702, W0805 and W0803, with
//! `s_ids_match`: two numbers are equal exactly when their names are equal.
//! `proofs/link/src/names_link.rs` uses them with the mirror of
//! `proofs/link/src/rows_link.rs`.
//!
//! `crates/weft-check/src/rules.rs` calls [`effect_rules`]. `proofs/link`
//! includes this file.

// The Verus code compares lengths and returns early in the forms that
// Verus reads.
#![allow(
    clippy::len_zero,
    clippy::needless_range_loop,
    clippy::ptr_arg,
    clippy::missing_const_for_fn,
    clippy::type_complexity,
    clippy::too_many_lines,
    clippy::wildcard_imports,
    clippy::question_mark,
    clippy::manual_let_else,
    clippy::suspicious_operation_groupings,
    clippy::branches_sharing_code,
    clippy::semicolon_if_nothing_returned,
    clippy::vec_init_then_push
)]

use crate::eff_rows::*;
use crate::ids::{HandlerId, Id, NodeId};
use crate::sorted::*;
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// The facts
// ---------------------------------------------------------------------------

/// A `handle` expression: `handler(H, E)` and `sim_root(H)`.
///
/// It is the field `rec` of the record of the handler in `weft_facts::FnFacts`
/// (`weft_facts::HandlerInfo`), so that no copy is between the facts and
/// [`EffTables`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct THandler {
    /// The handled effect.
    pub effect: String,
    /// `sim_root(H)`.
    pub sim_root: bool,
}

/// The facts of the effect names of one function, as they are.
pub struct EffTables<'a> {
    /// `has_signature()`.
    pub has_signature: bool,
    /// `library()`.
    pub library: bool,
    /// `started()`.
    pub started: bool,
    /// `no_runtime()`.
    pub no_runtime: bool,
    /// `declared_effect(E)`.
    pub declared_effect: &'a [String],
    /// `escapes_at(P, E)`.
    pub escapes_at: &'a [(NodeId, String)],
    /// `std_effect(E)`.
    pub std_effects: &'a [String],
    /// `handler(H, E)` and `sim_root(H)`: handler `H` is the handler of index `H`.
    pub handlers: Vec<&'a THandler>,
    /// `clause_performs(H, E)`.
    pub clause_performs: &'a [(HandlerId, String)],
    /// `sim_run_at(P)`.
    pub sim_run_at: &'a [NodeId],
    /// `fn_arg_effect(P, I, E)`.
    pub fn_arg_effect: &'a [(NodeId, u32, String)],
    /// `param_effect(P, I, E)`.
    pub param_effect: &'a [(NodeId, u32, String)],
    /// `fn_flow_effect(P, K, E)`.
    pub fn_flow_effect: &'a [(NodeId, u32, String)],
    /// `flow_effect(P, K, E)`.
    pub flow_effect: &'a [(NodeId, u32, String)],
}

/// The names of a list of names.
pub open spec fn sv1(s: Seq<String>) -> Seq<Seq<char>> {
    Seq::new(s.len(), |k: int| s[k]@)
}

/// The facts `(A, E)` with the names of their effects.
pub open spec fn sv2<A>(s: Seq<(A, String)>) -> Seq<(A, Seq<char>)> {
    Seq::new(s.len(), |k: int| (s[k].0, s[k].1@))
}

/// The facts `(P, I, E)` with the names of their effects.
pub open spec fn sv3(s: Seq<(NodeId, u32, String)>) -> Seq<(NodeId, u32, Seq<char>)> {
    Seq::new(s.len(), |k: int| (s[k].0, s[k].1, s[k].2@))
}

/// The names of the effects of the facts `(A, E)`.
pub open spec fn sn2<A>(s: Seq<(A, String)>) -> Seq<Seq<char>> {
    Seq::new(s.len(), |k: int| s[k].1@)
}

/// The names of the effects of the facts `(P, I, E)`.
pub open spec fn sn3(s: Seq<(NodeId, u32, String)>) -> Seq<Seq<char>> {
    Seq::new(s.len(), |k: int| s[k].2@)
}

/// The names of the effects of the handlers.
pub open spec fn snh(s: Seq<&THandler>) -> Seq<Seq<char>> {
    Seq::new(s.len(), |k: int| s[k].effect@)
}

/// The names of a list of references to names.
pub open spec fn svr(s: Seq<&String>) -> Seq<Seq<char>> {
    Seq::new(s.len(), |k: int| s[k]@)
}

// ---------------------------------------------------------------------------
// The rules of the spec
// ---------------------------------------------------------------------------

/// `unauthorized_effect(P, E) :- has_signature(), escapes_at(P, E), !declared_effect(E).`
pub open spec fn s_unauthorized_effect(t: EffTables, x: (NodeId, Seq<char>)) -> bool {
    &&& t.has_signature
    &&& sv2(t.escapes_at@).contains(x)
    &&& !sv1(t.declared_effect@).contains(x.1)
}

/// `arg_effect_outside(P, I, E) :- fn_arg_effect(P, I, E), !param_effect(P, I, E).`
pub open spec fn s_arg_effect_outside(t: EffTables, x: (NodeId, u32, Seq<char>)) -> bool {
    sv3(t.fn_arg_effect@).contains(x) && !sv3(t.param_effect@).contains(x)
}

/// `flow_effect_outside(P, K, E) :- fn_flow_effect(P, K, E), !flow_effect(P, K, E).`
pub open spec fn s_flow_effect_outside(t: EffTables, x: (NodeId, u32, Seq<char>)) -> bool {
    sv3(t.fn_flow_effect@).contains(x) && !sv3(t.flow_effect@).contains(x)
}

/// `unhandled_effect(P, E) :- started(), escapes_at(P, E), !std_effect(E).`
pub open spec fn s_unhandled_effect(t: EffTables, x: (NodeId, Seq<char>)) -> bool {
    &&& t.started
    &&& sv2(t.escapes_at@).contains(x)
    &&& !sv1(t.std_effects@).contains(x.1)
}

/// `embedded_effect(P, E) :- started(), no_runtime(), escapes_at(P, E), std_effect(E).`
pub open spec fn s_embedded_effect(t: EffTables, x: (NodeId, Seq<char>)) -> bool {
    &&& t.started
    &&& t.no_runtime
    &&& sv2(t.escapes_at@).contains(x)
    &&& sv1(t.std_effects@).contains(x.1)
}

/// `handler(H, _)`: `H` is a handler of the facts.
pub open spec fn s_handler(t: EffTables, h: HandlerId) -> bool {
    h.spec_ix() < t.handlers@.len()
}

/// The effect `E` of `handler(H, E)`.
pub open spec fn s_handler_effect(t: EffTables, h: HandlerId) -> Seq<char> {
    t.handlers@[h.spec_ix() as int].effect@
}

/// `forwards(H) :- sim_root(H).` and
/// `forwards(H) :- handler(H, E), clause_performs(H, E).`
pub open spec fn s_forwards(t: EffTables, h: HandlerId) -> bool {
    &&& s_handler(t, h)
    &&& (t.handlers@[h.spec_ix() as int].sim_root || sv2(t.clause_performs@).contains((h, s_handler_effect(t, h))))
}

/// `root_handler_in_lib(H) :- library(), handler(H, E), std_effect(E), !forwards(H).`
pub open spec fn s_root_handler_in_lib(t: EffTables, h: HandlerId) -> bool {
    &&& t.library
    &&& s_handler(t, h)
    &&& sv1(t.std_effects@).contains(s_handler_effect(t, h))
    &&& !s_forwards(t, h)
}

/// `sim_in_lib(P) :- library(), sim_run_at(P).`
pub open spec fn s_sim_in_lib(t: EffTables, p: NodeId) -> bool {
    t.library && t.sim_run_at@.contains(p)
}

// ---------------------------------------------------------------------------
// The numbers of the names
// ---------------------------------------------------------------------------

/// The names in `r` are distinct.
pub open spec fn s_distinct(r: Seq<Seq<char>>) -> bool {
    forall|a: int, b: int| 0 <= a < r.len() && 0 <= b < r.len() && a != b ==> #[trigger] r[a] != #[trigger] r[b]
}

/// The number of `names[k]` is `ids[k]`: the name of index `ids[k]` in `reps`.
pub open spec fn s_ids_of(reps: Seq<Seq<char>>, ids: Seq<usize>, names: Seq<Seq<char>>) -> bool {
    &&& ids.len() == names.len()
    &&& forall|k: int| 0 <= k < ids.len() ==> (#[trigger] ids[k]) < reps.len() && reps[ids[k] as int] == names[k]
}

/// Two numbers are equal exactly when their names are equal.
pub open spec fn s_ids_match(a: Seq<usize>, an: Seq<Seq<char>>, b: Seq<usize>, bn: Seq<Seq<char>>) -> bool {
    &&& a.len() == an.len()
    &&& b.len() == bn.len()
    &&& forall|i: int, j: int| 0 <= i < a.len() && 0 <= j < b.len() ==> (#[trigger] a[i] == #[trigger] b[j]) == (an[i] == bn[j])
}

/// The numbers of the names: the distinct names `reps`, in the order of
/// their bytes (`sorted::s_lex`).
pub struct Names<'a> {
    /// The distinct names. The number of a name is its index here.
    pub reps: Vec<&'a String>,
}

/// The names of `x`.
pub open spec fn s_reps(x: Names) -> Seq<Seq<char>> {
    svr(x.reps@)
}

/// Each name of `reps` comes before the names after it (`SortKey::s_le`),
/// and not after them.
pub open spec fn s_strict(reps: Seq<&String>) -> bool {
    forall|a: int, b: int| 0 <= a < b < reps.len() ==> !<&String as SortKey>::s_le(#[trigger] reps[b], #[trigger] reps[a])
}

/// Names in a strict order are distinct.
proof fn lemma_strict<'a>(reps: Seq<&'a String>)
    requires
        s_strict(reps),
    ensures
        s_distinct(svr(reps)),
{
    assert forall|a: int, b: int| 0 <= a < svr(reps).len() && 0 <= b < svr(reps).len() && a != b implies #[trigger] svr(
        reps,
    )[a] != #[trigger] svr(reps)[b] by {
        lemma_same_name(reps[a], reps[b]);
        if a < b {
            assert(!<&String as SortKey>::s_le(reps[b], reps[a]));
        } else {
            assert(!<&String as SortKey>::s_le(reps[a], reps[b]));
        }
    }
}

/// The distinct names of `all`, in the order of their bytes, and the
/// number of each name of `all`.
///
/// The sort of the names
/// (`sorted::sort_index`) takes `O(n log n)` comparisons of names, also
/// when many names have equal hashes. Equal names are next to each other
/// in the sort, so one pass gives the numbers.
pub fn names_of<'a>(all: &Vec<&'a String>) -> (r: (Names<'a>, Vec<usize>))
    ensures
        s_distinct(s_reps(r.0)),
        s_ids_of(s_reps(r.0), r.1@, svr(all@)),
{
    let p = sort_index(all);
    let mut reps: Vec<&'a String> = Vec::new();
    let mut ids: Vec<usize> = Vec::new();
    let mut k: usize = 0;
    while k < all.len()
        invariant
            k <= all@.len(),
            ids@.len() == k,
        decreases all@.len() - k,
    {
        ids.push(0);
        k += 1;
    }
    let mut q: usize = 0;
    while q < p.len()
        invariant
            s_sort_index(all@, p@),
            q <= p@.len(),
            ids@.len() == all@.len(),
            s_strict(reps@),
            reps@.len() > 0 ==> forall|y: int| q <= y < p@.len() ==> <&String as SortKey>::s_le(
                reps@.last(),
                all@[#[trigger] p@[y] as int],
            ),
            forall|y: int| 0 <= y < q ==> (#[trigger] ids@[p@[y] as int]) < reps@.len() && reps@[ids@[p@[y] as int] as int]@
                == all@[p@[y] as int]@,
        decreases p@.len() - q,
    {
        let t = p[q];
        let cur = all[t];
        let fresh = if reps.len() == 0 {
            true
        } else {
            !<&String as SortKey>::le(&cur, &reps[reps.len() - 1])
        };
        let ghost old = reps@;
        if fresh {
            proof {
                assert forall|a: int| 0 <= a < old.len() implies !<&String as SortKey>::s_le(cur, #[trigger] old[a]) by {
                    let l = old.last();
                    if a < old.len() - 1 {
                        assert(!<&String as SortKey>::s_le(old[old.len() - 1], old[a]));
                        <&String as SortKey>::lemma_total(old[a], l);
                        if <&String as SortKey>::s_le(cur, old[a]) {
                            <&String as SortKey>::lemma_trans(cur, old[a], l);
                        }
                    }
                }
            }
            reps.push(cur);
            proof {
                assert forall|a: int, b: int| 0 <= a < b < reps@.len() implies !<&String as SortKey>::s_le(
                    #[trigger] reps@[b],
                    #[trigger] reps@[a],
                ) by {
                    if b < old.len() {
                        assert(reps@[a] == old[a] && reps@[b] == old[b]);
                    } else {
                        assert(reps@[a] == old[a]);
                    }
                }
            }
        } else {
            proof {
                // The last name is not after `cur` and not before it.
                assert(<&String as SortKey>::s_le(old.last(), all@[p@[q as int] as int]));
                lemma_same_name(cur, old.last());
            }
        }
        let id = reps.len() - 1;
        let ghost old_ids = ids@;
        ids.set(t, id);
        proof {
            assert(reps@[id as int]@ == cur@);
            assert forall|y: int| 0 <= y < q + 1 implies (#[trigger] ids@[p@[y] as int]) < reps@.len()
                && reps@[ids@[p@[y] as int] as int]@ == all@[p@[y] as int]@ by {
                if p@[y] != t {
                    assert(ids@[p@[y] as int] == old_ids[p@[y] as int]);
                    assert(reps@[old_ids[p@[y] as int] as int] == old[old_ids[p@[y] as int] as int]);
                }
            }
            assert forall|y: int| q + 1 <= y < p@.len() implies <&String as SortKey>::s_le(
                reps@.last(),
                all@[#[trigger] p@[y] as int],
            ) by {
                assert(<&String as SortKey>::s_le(all@[p@[q as int] as int], all@[p@[y] as int]));
                if !fresh {
                    assert(<&String as SortKey>::s_le(old.last(), all@[p@[q as int] as int]));
                    assert(<&String as SortKey>::s_le(old.last(), all@[p@[y] as int]));
                }
            }
        }
        q += 1;
    }
    proof {
        lemma_strict(reps@);
        assert forall|k: int| 0 <= k < ids@.len() implies (#[trigger] ids@[k]) < svr(reps@).len() && svr(reps@)[ids@[k] as int]
            == svr(all@)[k] by {
            assert(p@.contains(k as usize));
            let y = choose|y: int| 0 <= y < p@.len() && p@[y] == k as usize;
            assert(ids@[p@[y] as int] < reps@.len());
        }
    }
    (Names { reps }, ids)
}

/// The names of `l` at the end of `all`.
fn append_names<'a>(all: &mut Vec<&'a String>, l: &Vec<&'a String>)
    ensures
        final(all)@ == old(all)@ + l@,
{
    let ghost start = all@;
    let mut i: usize = 0;
    while i < l.len()
        invariant
            i <= l@.len(),
            all@ == start + l@.subrange(0, i as int),
        decreases l@.len() - i,
    {
        all.push(l[i]);
        i += 1;
        proof {
            assert(all@ =~= start + l@.subrange(0, i as int));
        }
    }
    proof {
        assert(l@.subrange(0, l@.len() as int) =~= l@);
    }
}

/// The numbers `ids[off..off + n]`.
fn ids_part(ids: &Vec<usize>, off: usize, n: usize) -> (r: Vec<usize>)
    requires
        off + n <= ids@.len(),
    ensures
        r@ == ids@.subrange(off as int, off + n),
{
    let mut r: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            off + n <= ids@.len(),
            i <= n,
            r@ == ids@.subrange(off as int, off + i),
        decreases n - i,
    {
        let _len = ids.len();
        proof {
            assert(off + i < _len);
        }
        r.push(ids[off + i]);
        i += 1;
        proof {
            assert(r@ =~= ids@.subrange(off as int, off + i));
        }
    }
    r
}

/// The numbers of a part `l` of the names `all`, at `off`.
proof fn lemma_part<'a>(reps: Seq<Seq<char>>, ids: Seq<usize>, all: Seq<&'a String>, off: int, l: Seq<&'a String>)
    requires
        s_ids_of(reps, ids, svr(all)),
        0 <= off,
        off + l.len() <= all.len(),
        forall|k: int| 0 <= k < l.len() ==> #[trigger] all[off + k] == l[k],
    ensures
        s_ids_of(reps, ids.subrange(off, off + l.len()), svr(l)),
{
    let part = ids.subrange(off, off + l.len());
    assert forall|k: int| 0 <= k < part.len() implies (#[trigger] part[k]) < reps.len() && reps[part[k] as int] == svr(l)[k] by {
        assert(part[k] == ids[off + k]);
        assert(all[off + k] == l[k]);
        assert(svr(all)[off + k] == all[off + k]@);
    }
}

/// The numbers of the names of all the lists `lists`: the distinct names
/// of all the lists (`names_of`), and for each list the numbers of its
/// names.
fn number_lists<'a>(lists: &Vec<Vec<&'a String>>) -> (r: (Names<'a>, Vec<Vec<usize>>))
    ensures
        s_distinct(s_reps(r.0)),
        r.1@.len() == lists@.len(),
        forall|i: int| 0 <= i < lists@.len() ==> s_ids_of(s_reps(r.0), (#[trigger] r.1@[i])@, svr(lists@[i]@)),
{
    let mut all: Vec<&'a String> = Vec::new();
    let mut offs: Vec<usize> = Vec::new();
    let mut j: usize = 0;
    while j < lists.len()
        invariant
            j <= lists@.len(),
            offs@.len() == j,
            forall|i: int| 0 <= i < j ==> #[trigger] offs@[i] + lists@[i]@.len() <= all@.len(),
            forall|i: int, k: int| 0 <= i < j && 0 <= k < lists@[i]@.len() ==> all@[offs@[i] + k] == #[trigger] lists@[i]@[k],
        decreases lists@.len() - j,
    {
        let ghost before = all@;
        offs.push(all.len());
        append_names(&mut all, &lists[j]);
        proof {
            assert forall|i: int, k: int| 0 <= i < j + 1 && 0 <= k < lists@[i]@.len() implies all@[offs@[i] + k]
                == #[trigger] lists@[i]@[k] by {
                if i < j {
                    assert(all@[offs@[i] + k] == before[offs@[i] + k]);
                } else {
                    assert(offs@[i] == before.len());
                }
            }
        }
        j += 1;
    }
    let (x, ids) = names_of(&all);
    let mut parts: Vec<Vec<usize>> = Vec::new();
    let mut i: usize = 0;
    while i < lists.len()
        invariant
            i <= lists@.len(),
            offs@.len() == lists@.len(),
            ids@.len() == all@.len(),
            s_ids_of(s_reps(x), ids@, svr(all@)),
            forall|y: int| 0 <= y < lists@.len() ==> #[trigger] offs@[y] + lists@[y]@.len() <= all@.len(),
            forall|y: int, k: int| 0 <= y < lists@.len() && 0 <= k < lists@[y]@.len() ==> all@[offs@[y] + k] == #[trigger] lists@[y]@[k],
            parts@.len() == i,
            forall|y: int| 0 <= y < i ==> s_ids_of(s_reps(x), (#[trigger] parts@[y])@, svr(lists@[y]@)),
        decreases lists@.len() - i,
    {
        let part = ids_part(&ids, offs[i], lists[i].len());
        proof {
            lemma_part(s_reps(x), ids@, all@, offs@[i as int] as int, lists@[i as int]@);
        }
        parts.push(part);
        i += 1;
    }
    (x, parts)
}

/// Numbers that a list of distinct names gives are equal exactly when the
/// names are equal.
pub proof fn lemma_match(reps: Seq<Seq<char>>, a: Seq<usize>, an: Seq<Seq<char>>, b: Seq<usize>, bn: Seq<Seq<char>>)
    requires
        s_distinct(reps),
        s_ids_of(reps, a, an),
        s_ids_of(reps, b, bn),
    ensures
        s_ids_match(a, an, b, bn),
{
    assert forall|i: int, j: int| 0 <= i < a.len() && 0 <= j < b.len() implies (#[trigger] a[i] == #[trigger] b[j]) == (an[i]
        == bn[j]) by {
        assert(reps[a[i] as int] == an[i]);
        assert(reps[b[j] as int] == bn[j]);
        if a[i] != b[j] {
            assert(reps[a[i] as int] != reps[b[j] as int]);
        }
    }
}

/// With numbers that match the names, a row has the number of a perform
/// exactly when the names of the row have the name of the perform.
pub proof fn lemma_row_has(row: Seq<usize>, rn: Seq<Seq<char>>, perf: Seq<usize>, pn: Seq<Seq<char>>, j: int)
    requires
        s_ids_match(row, rn, perf, pn),
        0 <= j < perf.len(),
    ensures
        row.contains(perf[j]) == rn.contains(pn[j]),
{
    if row.contains(perf[j]) {
        let i = choose|i: int| 0 <= i < row.len() && row[i] == perf[j];
        assert(rn[i] == pn[j]);
    }
    if rn.contains(pn[j]) {
        let i = choose|i: int| 0 <= i < rn.len() && rn[i] == pn[j];
        assert(row[i] == perf[j]);
    }
}

// ---------------------------------------------------------------------------
// The references to the names of the facts
// ---------------------------------------------------------------------------

/// The names of `l`.
fn refs1<'a>(l: &'a [String]) -> (r: Vec<&'a String>)
    ensures
        svr(r@) == sv1(l@),
{
    let mut r: Vec<&'a String> = Vec::new();
    let mut i: usize = 0;
    while i < l.len()
        invariant
            i <= l@.len(),
            svr(r@) =~= sv1(l@).subrange(0, i as int),
        decreases l@.len() - i,
    {
        let ghost old_r = r@;
        r.push(&l[i]);
        proof {
            assert(svr(r@) =~= svr(old_r).push(sv1(l@)[i as int]));
            assert(sv1(l@).subrange(0, i as int + 1) =~= sv1(l@).subrange(0, i as int).push(sv1(l@)[i as int]));
        }
        i += 1;
    }
    proof {
        assert(sv1(l@).subrange(0, l@.len() as int) =~= sv1(l@));
    }
    r
}

/// The names of the effects of the facts `l`.
fn refs2<'a, A>(l: &'a [(A, String)]) -> (r: Vec<&'a String>)
    ensures
        svr(r@) == sn2(l@),
{
    let mut r: Vec<&'a String> = Vec::new();
    let mut i: usize = 0;
    while i < l.len()
        invariant
            i <= l@.len(),
            svr(r@) =~= sn2(l@).subrange(0, i as int),
        decreases l@.len() - i,
    {
        let ghost old_r = r@;
        r.push(&l[i].1);
        proof {
            assert(svr(r@) =~= svr(old_r).push(sn2(l@)[i as int]));
            assert(sn2(l@).subrange(0, i as int + 1) =~= sn2(l@).subrange(0, i as int).push(sn2(l@)[i as int]));
        }
        i += 1;
    }
    proof {
        assert(sn2(l@).subrange(0, l@.len() as int) =~= sn2(l@));
    }
    r
}

/// The names of the effects of the facts `l`.
fn refs3<'a>(l: &'a [(NodeId, u32, String)]) -> (r: Vec<&'a String>)
    ensures
        svr(r@) == sn3(l@),
{
    let mut r: Vec<&'a String> = Vec::new();
    let mut i: usize = 0;
    while i < l.len()
        invariant
            i <= l@.len(),
            svr(r@) =~= sn3(l@).subrange(0, i as int),
        decreases l@.len() - i,
    {
        let ghost old_r = r@;
        r.push(&l[i].2);
        proof {
            assert(svr(r@) =~= svr(old_r).push(sn3(l@)[i as int]));
            assert(sn3(l@).subrange(0, i as int + 1) =~= sn3(l@).subrange(0, i as int).push(sn3(l@)[i as int]));
        }
        i += 1;
    }
    proof {
        assert(sn3(l@).subrange(0, l@.len() as int) =~= sn3(l@));
    }
    r
}

/// The names of the effects of the handlers `l`.
fn refs_h<'a>(l: &Vec<&'a THandler>) -> (r: Vec<&'a String>)
    ensures
        svr(r@) == snh(l@),
{
    let mut r: Vec<&'a String> = Vec::new();
    let mut i: usize = 0;
    while i < l.len()
        invariant
            i <= l@.len(),
            svr(r@) =~= snh(l@).subrange(0, i as int),
        decreases l@.len() - i,
    {
        let ghost old_r = r@;
        let h: &'a THandler = l[i];
        r.push(&h.effect);
        proof {
            assert(svr(r@) =~= svr(old_r).push(snh(l@)[i as int]));
            assert(snh(l@).subrange(0, i as int + 1) =~= snh(l@).subrange(0, i as int).push(snh(l@)[i as int]));
        }
        i += 1;
    }
    proof {
        assert(snh(l@).subrange(0, l@.len() as int) =~= snh(l@));
    }
    r
}

// ---------------------------------------------------------------------------
// The selection of facts
// ---------------------------------------------------------------------------

/// The facts `src[o[q]]`: a fact is in `out` exactly when it is a fact of
/// `src` at an index that `o` has.
pub proof fn lemma_sel<T>(src: Seq<T>, o: Seq<usize>, out: Seq<T>, keep: spec_fn(int) -> bool)
    requires
        src.len() < usize::MAX,
        out.len() == o.len(),
        forall|q: int| 0 <= q < o.len() ==> (#[trigger] o[q]) < src.len() && out[q] == src[o[q] as int],
        forall|j: int| 0 <= j < src.len() ==> (o.contains(j as usize) == #[trigger] keep(j)),
    ensures
        forall|x: T| #[trigger] out.contains(x) == exists|j: int| 0 <= j < src.len() && src[j] == x && #[trigger] keep(j),
{
    assert forall|x: T| #[trigger] out.contains(x) == exists|j: int| 0 <= j < src.len() && src[j] == x && #[trigger] keep(j) by {
        if out.contains(x) {
            let q = choose|q: int| 0 <= q < out.len() && out[q] == x;
            let j = o[q] as int;
            assert(o.contains(j as usize));
            assert(keep(j));
        }
        if exists|j: int| 0 <= j < src.len() && src[j] == x && #[trigger] keep(j) {
            let j = choose|j: int| 0 <= j < src.len() && src[j] == x && #[trigger] keep(j);
            assert(o.contains(j as usize));
            let q = choose|q: int| 0 <= q < o.len() && o[q] == j as usize;
            assert(o[q] < src.len());
            assert(out[q] == x);
        }
    }
}

/// The facts of `l` at the indexes `o`, in the order of `o`.
fn select2(l: &[(NodeId, String)], o: &Vec<usize>) -> (r: Vec<(NodeId, String)>)
    requires
        forall|q: int| 0 <= q < o@.len() ==> (#[trigger] o@[q]) < l@.len(),
    ensures
        r@.len() == o@.len(),
        forall|q: int| 0 <= q < o@.len() ==> #[trigger] sv2(r@)[q] == sv2(l@)[o@[q] as int],
{
    let mut r: Vec<(NodeId, String)> = Vec::new();
    let mut q: usize = 0;
    while q < o.len()
        invariant
            q <= o@.len(),
            forall|k: int| 0 <= k < o@.len() ==> (#[trigger] o@[k]) < l@.len(),
            r@.len() == q,
            forall|k: int| 0 <= k < q ==> #[trigger] sv2(r@)[k] == sv2(l@)[o@[k] as int],
        decreases o@.len() - q,
    {
        let e = &l[o[q]];
        let c = e.1.clone();
        let ghost old_r = r@;
        r.push((e.0, c));
        proof {
            assert forall|k: int| 0 <= k < q + 1 implies #[trigger] sv2(r@)[k] == sv2(l@)[o@[k] as int] by {
                if k < q {
                    assert(r@[k] == old_r[k]);
                    assert(sv2(old_r)[k] == sv2(l@)[o@[k] as int]);
                }
            }
        }
        q += 1;
    }
    r
}

/// The facts of `l` at the indexes `o`, in the order of `o`.
fn select3(l: &[(NodeId, u32, String)], o: &Vec<usize>) -> (r: Vec<(NodeId, u32, String)>)
    requires
        forall|q: int| 0 <= q < o@.len() ==> (#[trigger] o@[q]) < l@.len(),
    ensures
        r@.len() == o@.len(),
        forall|q: int| 0 <= q < o@.len() ==> #[trigger] sv3(r@)[q] == sv3(l@)[o@[q] as int],
{
    let mut r: Vec<(NodeId, u32, String)> = Vec::new();
    let mut q: usize = 0;
    while q < o.len()
        invariant
            q <= o@.len(),
            forall|k: int| 0 <= k < o@.len() ==> (#[trigger] o@[k]) < l@.len(),
            r@.len() == q,
            forall|k: int| 0 <= k < q ==> #[trigger] sv3(r@)[k] == sv3(l@)[o@[k] as int],
        decreases o@.len() - q,
    {
        let e = &l[o[q]];
        let c = e.2.clone();
        let ghost old_r = r@;
        r.push((e.0, e.1, c));
        proof {
            assert forall|k: int| 0 <= k < q + 1 implies #[trigger] sv3(r@)[k] == sv3(l@)[o@[k] as int] by {
                if k < q {
                    assert(r@[k] == old_r[k]);
                    assert(sv3(old_r)[k] == sv3(l@)[o@[k] as int]);
                }
            }
        }
        q += 1;
    }
    r
}

// ---------------------------------------------------------------------------
// The index of the keys (P, I, E)
// ---------------------------------------------------------------------------

/// The list `keys` has the key `k`. `p` is the sorted index of the keys
/// (`sorted::s_sort_index`), and a binary search finds `k`.
fn has_key3(keys: &Vec<(usize, u32, usize)>, p: &Vec<usize>, k: (usize, u32, usize)) -> (r: bool)
    requires
        s_sort_index(keys@, p@),
    ensures
        r == keys@.contains(k),
{
    let r = find(keys, p, &k);
    proof {
        if r {
            let t = choose|t: int| 0 <= t < keys@.len() && #[trigger] s_same(keys@[t], k);
            assert(keys@[t] == k);
        }
        if keys@.contains(k) {
            let t = choose|t: int| 0 <= t < keys@.len() && keys@[t] == k;
            assert(s_same(keys@[t], k));
        }
    }
    r
}

/// The keys of the facts `l` with the numbers `ids` of their names.
pub open spec fn spec_keys3(l: Seq<(NodeId, u32, String)>, ids: Seq<usize>) -> Seq<(usize, u32, usize)> {
    Seq::new(l.len(), |k: int| (l[k].0.spec_ix(), l[k].1, ids[k]))
}

/// The keys of the facts `l` with the numbers `ids` of their names.
fn keys3(l: &[(NodeId, u32, String)], ids: &Vec<usize>) -> (r: Vec<(usize, u32, usize)>)
    requires
        ids@.len() == l@.len(),
    ensures
        r@ == spec_keys3(l@, ids@),
{
    let mut r: Vec<(usize, u32, usize)> = Vec::new();
    let mut i: usize = 0;
    while i < l.len()
        invariant
            i <= l@.len(),
            ids@.len() == l@.len(),
            r@ =~= spec_keys3(l@, ids@).subrange(0, i as int),
        decreases l@.len() - i,
    {
        r.push((l[i].0.ix(), l[i].1, ids[i]));
        i += 1;
    }
    proof {
        assert(spec_keys3(l@, ids@).subrange(0, l@.len() as int) =~= spec_keys3(l@, ids@));
    }
    r
}

/// The facts of `perf` that `allowed` does not have (W0705). `pids` and
/// `aids` are the numbers of their names.
fn outside3(
    perf: &[(NodeId, u32, String)],
    pids: &Vec<usize>,
    allowed: &[(NodeId, u32, String)],
    aids: &Vec<usize>,
) -> (r: Option<Vec<(NodeId, u32, String)>>)
    requires
        s_ids_match(aids@, sn3(allowed@), pids@, sn3(perf@)),
    ensures
        r matches Some(out) ==> forall|x: (NodeId, u32, Seq<char>)| #[trigger] sv3(out@).contains(x) == (sv3(perf@).contains(
            x,
        ) && !sv3(allowed@).contains(x)),
{
    if perf.len() == usize::MAX {
        return None;
    }
    let ak = keys3(allowed, aids);
    let pk = keys3(perf, pids);
    let idx = sort_index(&ak);
    let ghost keep = |j: int| !sv3(allowed@).contains(sv3(perf@)[j]);
    let mut o: Vec<usize> = Vec::new();
    let mut k: usize = 0;
    while k < perf.len()
        invariant
            k <= perf@.len(),
            perf@.len() < usize::MAX,
            pk@ == spec_keys3(perf@, pids@),
            ak@ == spec_keys3(allowed@, aids@),
            s_sort_index(ak@, idx@),
            s_ids_match(aids@, sn3(allowed@), pids@, sn3(perf@)),
            keep == (|j: int| !sv3(allowed@).contains(sv3(perf@)[j])),
            forall|q: int| 0 <= q < o@.len() ==> (#[trigger] o@[q]) < k,
            forall|j: int| 0 <= j < perf@.len() ==> (o@.contains(j as usize) == (j < k && #[trigger] keep(j))),
        decreases perf@.len() - k,
    {
        let found = has_key3(&ak, &idx, pk[k]);
        proof {
            // The keys have the key of fact `k` exactly when `allowed` has
            // the fact `k` of `perf` with the same name.
            let pkk = pk@[k as int];
            if ak@.contains(pkk) {
                let t = choose|t: int| 0 <= t < ak@.len() && ak@[t] == pkk;
                assert(aids@[t] == pids@[k as int]);
                assert(sn3(allowed@)[t] == sn3(perf@)[k as int]);
                NodeId::lemma_ix_inj(allowed@[t].0, perf@[k as int].0);
                assert(sv3(allowed@)[t] == sv3(perf@)[k as int]);
            }
            if sv3(allowed@).contains(sv3(perf@)[k as int]) {
                let t = choose|t: int| 0 <= t < sv3(allowed@).len() && sv3(allowed@)[t] == sv3(perf@)[k as int];
                assert(sn3(allowed@)[t] == sn3(perf@)[k as int]);
                assert(aids@[t] == pids@[k as int]);
                assert(ak@[t] == pkk);
            }
        }
        let ghost old_o = o@;
        if !found {
            o.push(k);
        }
        proof {
            assert forall|j: int| 0 <= j < perf@.len() implies (o@.contains(j as usize) == (j < k + 1 && #[trigger] keep(j))) by {
                if o@.contains(j as usize) {
                    let q = choose|q: int| 0 <= q < o@.len() && o@[q] == j as usize;
                    if q < old_o.len() {
                        assert(old_o[q] == j as usize);
                        assert(old_o.contains(j as usize));
                    }
                }
                if j < k && keep(j) {
                    assert(old_o.contains(j as usize));
                    let q = choose|q: int| 0 <= q < old_o.len() && old_o[q] == j as usize;
                    assert(o@[q] == j as usize);
                }
                if j == k && keep(j) {
                    assert(o@[o@.len() - 1] == j as usize);
                }
                if j < k && o@.contains(j as usize) && !old_o.contains(j as usize) {
                    assert(o@[o@.len() - 1] == k);
                }
            }
        }
        k += 1;
    }
    let out = select3(perf, &o);
    proof {
        lemma_sel(sv3(perf@), o@, sv3(out@), keep);
        assert forall|x: (NodeId, u32, Seq<char>)| #[trigger] sv3(out@).contains(x) == (sv3(perf@).contains(x) && !sv3(
            allowed@,
        ).contains(x)) by {
            if sv3(perf@).contains(x) && !sv3(allowed@).contains(x) {
                let j = choose|j: int| 0 <= j < sv3(perf@).len() && sv3(perf@)[j] == x;
                assert(keep(j));
            }
        }
    }
    Some(out)
}

// ---------------------------------------------------------------------------
// The decisions
// ---------------------------------------------------------------------------

/// The results of [`effect_rules`].
pub struct EffHits {
    /// `unauthorized_effect(P, E)` (W0702).
    pub unauthorized_effect: Vec<(NodeId, String)>,
    /// `arg_effect_outside(P, I, E)` (W0705).
    pub arg_effect_outside: Vec<(NodeId, u32, String)>,
    /// `flow_effect_outside(P, K, E)` (W0705).
    pub flow_effect_outside: Vec<(NodeId, u32, String)>,
    /// `unhandled_effect(P, E)` (W0805).
    pub unhandled_effect: Vec<(NodeId, String)>,
    /// `embedded_effect(P, E)` (W0803).
    pub embedded_effect: Vec<(NodeId, String)>,
    /// `root_handler_in_lib(H)` (W0801).
    pub root_handler_in_lib: Vec<HandlerId>,
    /// `sim_in_lib(P)` (W0802).
    pub sim_in_lib: Vec<NodeId>,
    /// The count of distinct names.
    pub effects: usize,
    /// The numbers of the names of `declared_effect`.
    pub row: Vec<usize>,
    /// The numbers of the names of `escapes_at`.
    pub performs: Vec<usize>,
    /// The numbers of the names of `std_effect`.
    pub std_row: Vec<usize>,
}

/// The rows of numbers of the results: each number is below the count of
/// names, and two numbers are equal exactly when their names are equal.
pub open spec fn s_rows_ok(t: EffTables, h: EffHits) -> bool {
    &&& s_ids_match(h.row@, sv1(t.declared_effect@), h.performs@, sn2(t.escapes_at@))
    &&& s_ids_match(h.std_row@, sv1(t.std_effects@), h.performs@, sn2(t.escapes_at@))
    &&& forall|k: int| 0 <= k < h.row@.len() ==> (#[trigger] h.row@[k]) < h.effects
    &&& forall|k: int| 0 <= k < h.std_row@.len() ==> (#[trigger] h.std_row@[k]) < h.effects
    &&& h.performs@.len() < usize::MAX
}

/// The results are exactly the relations of the spec on the facts `t`, and
/// the row checks of `eff_rows` gave the results of W0702, W0805 and W0803.
pub open spec fn s_hits_exact(t: EffTables, h: EffHits) -> bool {
    &&& forall|x: (NodeId, Seq<char>)| #[trigger] sv2(h.unauthorized_effect@).contains(x) == s_unauthorized_effect(t, x)
    &&& forall|x: (NodeId, u32, Seq<char>)| #[trigger] sv3(h.arg_effect_outside@).contains(x) == s_arg_effect_outside(t, x)
    &&& forall|x: (NodeId, u32, Seq<char>)| #[trigger] sv3(h.flow_effect_outside@).contains(x) == s_flow_effect_outside(t, x)
    &&& forall|x: (NodeId, Seq<char>)| #[trigger] sv2(h.unhandled_effect@).contains(x) == s_unhandled_effect(t, x)
    &&& forall|x: (NodeId, Seq<char>)| #[trigger] sv2(h.embedded_effect@).contains(x) == s_embedded_effect(t, x)
    &&& forall|x: HandlerId| #[trigger] h.root_handler_in_lib@.contains(x) == s_root_handler_in_lib(t, x)
    &&& forall|p: NodeId| #[trigger] h.sim_in_lib@.contains(p) == s_sim_in_lib(t, p)
    &&& s_rows_ok(t, h)
    &&& t.has_signature ==> h.unauthorized_effect@.len() == spec_outside(h.row@, h.performs@).len()
    &&& !t.has_signature ==> h.unauthorized_effect@.len() == 0
    &&& t.started ==> h.unhandled_effect@.len() == spec_unhandled(h.std_row@, h.performs@).len()
        && h.embedded_effect@.len() == spec_embedded(h.std_row@, t.no_runtime, h.performs@).len()
    &&& !t.started ==> h.unhandled_effect@.len() == 0 && h.embedded_effect@.len() == 0
}

/// The facts at the indexes `o` of `escapes_at`, where `o` has an index
/// exactly when `keep` holds: exactly the facts with `keep`.
proof fn lemma_escapes(t: EffTables, o: Seq<usize>, out: Seq<(NodeId, String)>, keep: spec_fn(int) -> bool)
    requires
        t.escapes_at@.len() < usize::MAX,
        out.len() == o.len(),
        forall|q: int| 0 <= q < o.len() ==> (#[trigger] o[q]) < t.escapes_at@.len(),
        forall|q: int| 0 <= q < o.len() ==> #[trigger] sv2(out)[q] == sv2(t.escapes_at@)[o[q] as int],
        forall|j: int| 0 <= j < t.escapes_at@.len() ==> (o.contains(j as usize) == #[trigger] keep(j)),
    ensures
        forall|x: (NodeId, Seq<char>)| #[trigger] sv2(out).contains(x) == exists|j: int|
            0 <= j < t.escapes_at@.len() && sv2(t.escapes_at@)[j] == x && #[trigger] keep(j),
{
    lemma_sel(sv2(t.escapes_at@), o, sv2(out), keep);
}

/// The decisions of the rules of the effect names (`s_hits_exact`).
///
/// The rules are W0702, W0705, W0805, W0803, W0801 and W0802. `None` only when a list of facts has
/// `usize::MAX` facts, or a handler has an index that does not fit in an
/// id.
pub fn effect_rules(t: &EffTables) -> (r: Option<EffHits>)
    ensures
        r matches Some(h) ==> s_hits_exact(*t, h),
{
    let l_decl = refs1(t.declared_effect);
    let l_esc = refs2(t.escapes_at);
    let l_std = refs1(t.std_effects);
    let l_cp = refs2(t.clause_performs);
    let l_h = refs_h(&t.handlers);
    let l_fa = refs3(t.fn_arg_effect);
    let l_pe = refs3(t.param_effect);
    let l_ff = refs3(t.fn_flow_effect);
    let l_fe = refs3(t.flow_effect);
    // All the names, sorted once: the distinct names and the numbers of
    // the names of each list.
    let mut lists: Vec<Vec<&String>> = Vec::new();
    lists.push(l_decl);
    lists.push(l_esc);
    lists.push(l_std);
    lists.push(l_cp);
    lists.push(l_h);
    lists.push(l_fa);
    lists.push(l_pe);
    lists.push(l_ff);
    lists.push(l_fe);
    let (x, nums) = number_lists(&lists);
    let ids_decl = ids_part(&nums[0], 0, nums[0].len());
    let ids_esc = ids_part(&nums[1], 0, nums[1].len());
    let ids_std = ids_part(&nums[2], 0, nums[2].len());
    let ids_cp = ids_part(&nums[3], 0, nums[3].len());
    let ids_h = ids_part(&nums[4], 0, nums[4].len());
    let ids_fa = ids_part(&nums[5], 0, nums[5].len());
    let ids_pe = ids_part(&nums[6], 0, nums[6].len());
    let ids_ff = ids_part(&nums[7], 0, nums[7].len());
    let ids_fe = ids_part(&nums[8], 0, nums[8].len());
    proof {
        assert(nums@[0]@.subrange(0, nums@[0]@.len() as int) =~= nums@[0]@);
        assert(s_ids_of(s_reps(x), nums@[0]@, svr(lists@[0]@)));
        assert(nums@[1]@.subrange(0, nums@[1]@.len() as int) =~= nums@[1]@);
        assert(s_ids_of(s_reps(x), nums@[1]@, svr(lists@[1]@)));
        assert(nums@[2]@.subrange(0, nums@[2]@.len() as int) =~= nums@[2]@);
        assert(s_ids_of(s_reps(x), nums@[2]@, svr(lists@[2]@)));
        assert(nums@[3]@.subrange(0, nums@[3]@.len() as int) =~= nums@[3]@);
        assert(s_ids_of(s_reps(x), nums@[3]@, svr(lists@[3]@)));
        assert(nums@[4]@.subrange(0, nums@[4]@.len() as int) =~= nums@[4]@);
        assert(s_ids_of(s_reps(x), nums@[4]@, svr(lists@[4]@)));
        assert(nums@[5]@.subrange(0, nums@[5]@.len() as int) =~= nums@[5]@);
        assert(s_ids_of(s_reps(x), nums@[5]@, svr(lists@[5]@)));
        assert(nums@[6]@.subrange(0, nums@[6]@.len() as int) =~= nums@[6]@);
        assert(s_ids_of(s_reps(x), nums@[6]@, svr(lists@[6]@)));
        assert(nums@[7]@.subrange(0, nums@[7]@.len() as int) =~= nums@[7]@);
        assert(s_ids_of(s_reps(x), nums@[7]@, svr(lists@[7]@)));
        assert(nums@[8]@.subrange(0, nums@[8]@.len() as int) =~= nums@[8]@);
        assert(s_ids_of(s_reps(x), nums@[8]@, svr(lists@[8]@)));
    }
    let ghost rf = s_reps(x);
    let neff = x.reps.len();
    proof {
        // The numbers of all lists come from the one list of names `rf`.
        lemma_match(rf, ids_decl@, sv1(t.declared_effect@), ids_esc@, sn2(t.escapes_at@));
        lemma_match(rf, ids_std@, sv1(t.std_effects@), ids_esc@, sn2(t.escapes_at@));
        lemma_match(rf, ids_std@, sv1(t.std_effects@), ids_h@, snh(t.handlers@));
        lemma_match(rf, ids_cp@, sn2(t.clause_performs@), ids_h@, snh(t.handlers@));
        lemma_match(rf, ids_pe@, sn3(t.param_effect@), ids_fa@, sn3(t.fn_arg_effect@));
        lemma_match(rf, ids_fe@, sn3(t.flow_effect@), ids_ff@, sn3(t.fn_flow_effect@));
    }
    if ids_esc.len() == usize::MAX {
        return None;
    }
    // W0702: the row check of the stated row.
    let unauthorized_effect = if t.has_signature {
        let o = row_outside(&ids_decl, &ids_esc);
        proof {
            lemma_upto(ids_decl@, ids_esc@, ids_esc@.len() as int);
        }
        let out = select2(t.escapes_at, &o);
        proof {
            let keep = |j: int| !sv1(t.declared_effect@).contains(sn2(t.escapes_at@)[j]);
            assert forall|j: int| 0 <= j < t.escapes_at@.len() implies (o@.contains(j as usize) == #[trigger] keep(j)) by {
                lemma_row_has(ids_decl@, sv1(t.declared_effect@), ids_esc@, sn2(t.escapes_at@), j);
            }
            lemma_escapes(*t, o@, out@, keep);
            assert forall|x: (NodeId, Seq<char>)| #[trigger] sv2(out@).contains(x) == s_unauthorized_effect(*t, x) by {
                    if sv2(t.escapes_at@).contains(x) {
                        let j = choose|j: int| 0 <= j < sv2(t.escapes_at@).len() && sv2(t.escapes_at@)[j] == x;
                        assert(sn2(t.escapes_at@)[j] == x.1);
                        if keep(j) {
                            assert(0 <= j < t.escapes_at@.len() && sv2(t.escapes_at@)[j] == x && keep(j));
                        }
                    }
                    if sv2(out@).contains(x) {
                        let j = choose|j: int| 0 <= j < t.escapes_at@.len() && sv2(t.escapes_at@)[j] == x && #[trigger] keep(j);
                        assert(sn2(t.escapes_at@)[j] == x.1);
                        assert(sv2(t.escapes_at@).contains(x));
                    }
                }
        }
        out
    } else {
        Vec::new()
    };
    // W0805, W0803: the row check of a body that the runtime starts.
    let (unhandled_effect, embedded_effect) = if t.started {
        let (o1, o2) = started_check(&ids_std, t.no_runtime, &ids_esc);
        proof {
            lemma_upto(ids_std@, ids_esc@, ids_esc@.len() as int);
        }
        let out1 = select2(t.escapes_at, &o1);
        let out2 = if t.no_runtime {
            select2(t.escapes_at, &o2)
        } else {
            Vec::new()
        };
        proof {
            let keep1 = |j: int| !sv1(t.std_effects@).contains(sn2(t.escapes_at@)[j]);
            let keep2 = |j: int| sv1(t.std_effects@).contains(sn2(t.escapes_at@)[j]);
            assert forall|j: int| 0 <= j < t.escapes_at@.len() implies (o1@.contains(j as usize) == #[trigger] keep1(j)) by {
                lemma_row_has(ids_std@, sv1(t.std_effects@), ids_esc@, sn2(t.escapes_at@), j);
            }
            assert forall|j: int| 0 <= j < t.escapes_at@.len() && t.no_runtime implies (o2@.contains(j as usize)
                == #[trigger] keep2(j)) by {
                lemma_row_has(ids_std@, sv1(t.std_effects@), ids_esc@, sn2(t.escapes_at@), j);
            }
            lemma_escapes(*t, o1@, out1@, keep1);
            assert forall|x: (NodeId, Seq<char>)| #[trigger] sv2(out1@).contains(x) == s_unhandled_effect(*t, x) by {
                    if sv2(t.escapes_at@).contains(x) {
                        let j = choose|j: int| 0 <= j < sv2(t.escapes_at@).len() && sv2(t.escapes_at@)[j] == x;
                        assert(sn2(t.escapes_at@)[j] == x.1);
                        if keep1(j) {
                            assert(0 <= j < t.escapes_at@.len() && sv2(t.escapes_at@)[j] == x && keep1(j));
                        }
                    }
                    if sv2(out1@).contains(x) {
                        let j = choose|j: int| 0 <= j < t.escapes_at@.len() && sv2(t.escapes_at@)[j] == x && #[trigger] keep1(j);
                        assert(sn2(t.escapes_at@)[j] == x.1);
                        assert(sv2(t.escapes_at@).contains(x));
                    }
                }
            if t.no_runtime {
                lemma_escapes(*t, o2@, out2@, keep2);
                assert forall|x: (NodeId, Seq<char>)| #[trigger] sv2(out2@).contains(x) == s_embedded_effect(*t, x) by {
                        if sv2(t.escapes_at@).contains(x) {
                            let j = choose|j: int| 0 <= j < sv2(t.escapes_at@).len() && sv2(t.escapes_at@)[j] == x;
                            assert(sn2(t.escapes_at@)[j] == x.1);
                            if keep2(j) {
                                assert(0 <= j < t.escapes_at@.len() && sv2(t.escapes_at@)[j] == x && keep2(j));
                            }
                        }
                        if sv2(out2@).contains(x) {
                            let j = choose|j: int| 0 <= j < t.escapes_at@.len() && sv2(t.escapes_at@)[j] == x && #[trigger] keep2(j);
                            assert(sn2(t.escapes_at@)[j] == x.1);
                            assert(sv2(t.escapes_at@).contains(x));
                        }
                    }
            } else {
                assert forall|x: (NodeId, Seq<char>)| #[trigger] sv2(out2@).contains(x) == s_embedded_effect(*t, x) by {
                    if sv2(out2@).contains(x) {
                        let q = choose|q: int| 0 <= q < sv2(out2@).len() && sv2(out2@)[q] == x;
                    }
                }
                assert(spec_embedded(ids_std@, t.no_runtime, ids_esc@).len() == 0);
            }
        }
        (out1, out2)
    } else {
        (Vec::new(), Vec::new())
    };
    // W0705: the facts of the performs that the allowed facts do not have.
    let arg_effect_outside = match outside3(t.fn_arg_effect, &ids_fa, t.param_effect, &ids_pe) {
        Some(v) => v,
        None => return None,
    };
    let flow_effect_outside = match outside3(t.fn_flow_effect, &ids_ff, t.flow_effect, &ids_fe) {
        Some(v) => v,
        None => return None,
    };
    // W0801: the handlers of a standard effect that do not forward it.
    let root_handler_in_lib = match root_handlers(t, &ids_std, &ids_cp, &ids_h, neff) {
        Some(v) => v,
        None => return None,
    };
    // W0802: `sim.run` in a library.
    let sim_in_lib = sims(t);
    let h = EffHits {
        unauthorized_effect,
        arg_effect_outside,
        flow_effect_outside,
        unhandled_effect,
        embedded_effect,
        root_handler_in_lib,
        sim_in_lib,
        effects: neff,
        row: ids_decl,
        performs: ids_esc,
        std_row: ids_std,
    };
    proof {
        assert(s_rows_ok(*t, h));
        if !t.has_signature {
            assert forall|x: (NodeId, Seq<char>)| #[trigger] sv2(h.unauthorized_effect@).contains(x) == s_unauthorized_effect(*t, x) by {
                if sv2(h.unauthorized_effect@).contains(x) {
                    let q = choose|q: int| 0 <= q < sv2(h.unauthorized_effect@).len() && sv2(h.unauthorized_effect@)[q] == x;
                }
            }
        }
        if !t.started {
            assert forall|x: (NodeId, Seq<char>)| #[trigger] sv2(h.unhandled_effect@).contains(x) == s_unhandled_effect(*t, x) by {
                if sv2(h.unhandled_effect@).contains(x) {
                    let q = choose|q: int| 0 <= q < sv2(h.unhandled_effect@).len() && sv2(h.unhandled_effect@)[q] == x;
                }
            }
            assert forall|x: (NodeId, Seq<char>)| #[trigger] sv2(h.embedded_effect@).contains(x) == s_embedded_effect(*t, x) by {
                if sv2(h.embedded_effect@).contains(x) {
                    let q = choose|q: int| 0 <= q < sv2(h.embedded_effect@).len() && sv2(h.embedded_effect@)[q] == x;
                }
            }
        }
    }
    Some(h)
}

/// W0801: `root_handler_in_lib(H)`. `ids_std`, `ids_cp` and `ids_h` are the
/// numbers of the names of `std_effect`, `clause_performs` and the
/// handlers. `None` only when a handler has an index that does not fit in
/// an id.
fn root_handlers(t: &EffTables, ids_std: &Vec<usize>, ids_cp: &Vec<usize>, ids_h: &Vec<usize>, neff: usize) -> (r: Option<
    Vec<HandlerId>,
>)
    requires
        forall|k: int| 0 <= k < ids_std@.len() ==> (#[trigger] ids_std@[k]) < neff,
        forall|k: int| 0 <= k < ids_h@.len() ==> (#[trigger] ids_h@[k]) < neff,
        s_ids_match(ids_std@, sv1(t.std_effects@), ids_h@, snh(t.handlers@)),
        s_ids_match(ids_cp@, sn2(t.clause_performs@), ids_h@, snh(t.handlers@)),
    ensures
        r matches Some(out) ==> forall|x: HandlerId| #[trigger] out@.contains(x) == s_root_handler_in_lib(*t, x),
{
    let nh = t.handlers.len();
    // `is_std[e]`: a name of `std_effect` has the number `e`.
    let mut is_std: Vec<bool> = Vec::new();
    let mut e: usize = 0;
    while e < neff
        invariant
            e <= neff,
            is_std@.len() == e,
            forall|y: int| 0 <= y < e ==> !#[trigger] is_std@[y],
        decreases neff - e,
    {
        is_std.push(false);
        e += 1;
    }
    let mut k: usize = 0;
    while k < ids_std.len()
        invariant
            k <= ids_std@.len(),
            is_std@.len() == neff,
            forall|q: int| 0 <= q < ids_std@.len() ==> (#[trigger] ids_std@[q]) < neff,
            forall|y: int| 0 <= y < neff ==> (#[trigger] is_std@[y] == exists|q: int| 0 <= q < k && ids_std@[q] == y),
        decreases ids_std@.len() - k,
    {
        let ghost old_s = is_std@;
        is_std.set(ids_std[k], true);
        proof {
            assert forall|y: int| 0 <= y < neff implies (#[trigger] is_std@[y] == exists|q: int| 0 <= q < k + 1 && ids_std@[q] == y) by {
                if y == ids_std@[k as int] {
                    assert(ids_std@[k as int] == y);
                } else {
                    assert(is_std@[y] == old_s[y]);
                    if exists|q: int| 0 <= q < k + 1 && ids_std@[q] == y {
                        let q = choose|q: int| 0 <= q < k + 1 && ids_std@[q] == y;
                        assert(q < k);
                    }
                }
            }
        }
        k += 1;
    }
    // `fwd[h]`: handler `h` forwards its effect.
    let mut fwd: Vec<bool> = Vec::new();
    let mut i: usize = 0;
    while i < nh
        invariant
            i <= nh,
            nh == t.handlers@.len(),
            fwd@.len() == i,
            forall|y: int| 0 <= y < i ==> #[trigger] fwd@[y] == t.handlers@[y].sim_root,
        decreases nh - i,
    {
        fwd.push(t.handlers[i].sim_root);
        i += 1;
    }
    let mut k: usize = 0;
    while k < t.clause_performs.len()
        invariant
            k <= t.clause_performs@.len(),
            nh == t.handlers@.len(),
            fwd@.len() == nh,
            ids_h@.len() == nh,
            ids_cp@.len() == t.clause_performs@.len(),
            forall|y: int| 0 <= y < nh ==> (#[trigger] fwd@[y] == (t.handlers@[y].sim_root || exists|q: int|
                0 <= q < k && t.clause_performs@[q].0.spec_ix() == y && ids_cp@[q] == ids_h@[y])),
        decreases t.clause_performs@.len() - k,
    {
        let g = t.clause_performs[k].0.ix();
        let ghost old_f = fwd@;
        if g < nh && ids_cp[k] == ids_h[g] {
            fwd.set(g, true);
        }
        proof {
            assert forall|y: int| 0 <= y < nh implies (#[trigger] fwd@[y] == (t.handlers@[y].sim_root || exists|q: int|
                0 <= q < k + 1 && t.clause_performs@[q].0.spec_ix() == y && ids_cp@[q] == ids_h@[y])) by {
                if exists|q: int| 0 <= q < k + 1 && t.clause_performs@[q].0.spec_ix() == y && ids_cp@[q] == ids_h@[y] {
                    let q = choose|q: int| 0 <= q < k + 1 && t.clause_performs@[q].0.spec_ix() == y && ids_cp@[q] == ids_h@[y];
                    if q == k {
                        assert(fwd@[y]);
                    }
                }
                if y != g as int || !(g < nh && ids_cp@[k as int] == ids_h@[g as int]) {
                    assert(fwd@[y] == old_f[y]);
                } else {
                    assert(t.clause_performs@[k as int].0.spec_ix() == y);
                }
            }
        }
        k += 1;
    }
    let mut out: Vec<HandlerId> = Vec::new();
    let mut i: usize = 0;
    while i < nh
        invariant
            i <= nh,
            nh == t.handlers@.len(),
            fwd@.len() == nh,
            is_std@.len() == neff,
            ids_h@.len() == nh,
            forall|q: int| 0 <= q < ids_h@.len() ==> (#[trigger] ids_h@[q]) < neff,
            forall|y: int| 0 <= y < neff ==> (#[trigger] is_std@[y] == exists|q: int| 0 <= q < ids_std@.len() && ids_std@[q] == y),
            forall|y: int| 0 <= y < nh ==> (#[trigger] fwd@[y] == (t.handlers@[y].sim_root || exists|q: int|
                0 <= q < t.clause_performs@.len() && t.clause_performs@[q].0.spec_ix() == y && ids_cp@[q] == ids_h@[y])),
            s_ids_match(ids_std@, sv1(t.std_effects@), ids_h@, snh(t.handlers@)),
            s_ids_match(ids_cp@, sn2(t.clause_performs@), ids_h@, snh(t.handlers@)),
            forall|x: HandlerId| #[trigger] out@.contains(x) == (x.spec_ix() < i && s_root_handler_in_lib(*t, x)),
        decreases nh - i,
    {
        let ghost old_out = out@;
        proof {
            // The flags of handler `i` are the relations of the spec.
            let y = i as int;
            let hid = ids_h@[y];
            assert(snh(t.handlers@)[y] == t.handlers@[y].effect@);
            if is_std@[hid as int] {
                let q = choose|q: int| 0 <= q < ids_std@.len() && ids_std@[q] == hid;
                assert(sv1(t.std_effects@)[q] == snh(t.handlers@)[y]);
            }
            if sv1(t.std_effects@).contains(snh(t.handlers@)[y]) {
                let q = choose|q: int| 0 <= q < sv1(t.std_effects@).len() && sv1(t.std_effects@)[q] == snh(t.handlers@)[y];
                assert(ids_std@[q] == hid);
            }
        }
        if t.library && is_std[ids_h[i]] && !fwd[i] {
            let id = match HandlerId::of_ix(i) {
                Some(id) => id,
                None => return None,
            };
            out.push(id);
        }
        proof {
            let y = i as int;
            assert forall|x: HandlerId| #[trigger] out@.contains(x) == (x.spec_ix() < i + 1 && s_root_handler_in_lib(*t, x)) by {
                if x.spec_ix() == i {
                    // `forwards(H)` of the spec is the flag `fwd`.
                    if sv2(t.clause_performs@).contains((x, s_handler_effect(*t, x))) {
                        let q = choose|q: int| 0 <= q < sv2(t.clause_performs@).len() && sv2(t.clause_performs@)[q] == (x, s_handler_effect(*t, x));
                        assert(sn2(t.clause_performs@)[q] == snh(t.handlers@)[y]);
                        assert(ids_cp@[q] == ids_h@[y]);
                    }
                    if exists|q: int| 0 <= q < t.clause_performs@.len() && t.clause_performs@[q].0.spec_ix() == y && ids_cp@[q] == ids_h@[y] {
                        let q = choose|q: int| 0 <= q < t.clause_performs@.len() && t.clause_performs@[q].0.spec_ix() == y && ids_cp@[q] == ids_h@[y];
                        assert(sn2(t.clause_performs@)[q] == snh(t.handlers@)[y]);
                        HandlerId::lemma_ix_inj(t.clause_performs@[q].0, x);
                        assert(sv2(t.clause_performs@)[q] == (x, s_handler_effect(*t, x)));
                    }
                    if out@.contains(x) && !old_out.contains(x) {
                        let q = choose|q: int| 0 <= q < out@.len() && out@[q] == x;
                        assert(q == old_out.len());
                    }
                    if s_root_handler_in_lib(*t, x) {
                        let id = out@[out@.len() - 1];
                        HandlerId::lemma_ix_inj(id, x);
                        assert(out@[out@.len() - 1] == x);
                    }
                } else {
                    if out@.contains(x) && !old_out.contains(x) {
                        let q = choose|q: int| 0 <= q < out@.len() && out@[q] == x;
                        assert(q == old_out.len());
                    }
                    if old_out.contains(x) {
                        let q = choose|q: int| 0 <= q < old_out.len() && old_out[q] == x;
                        assert(out@[q] == x);
                    }
                }
            }
        }
        i += 1;
    }
    Some(out)
}

/// W0802: `sim_in_lib(P)`.
fn sims(t: &EffTables) -> (r: Vec<NodeId>)
    ensures
        forall|p: NodeId| #[trigger] r@.contains(p) == s_sim_in_lib(*t, p),
{
    let mut out: Vec<NodeId> = Vec::new();
    if !t.library {
        proof {
            assert forall|p: NodeId| #[trigger] out@.contains(p) == s_sim_in_lib(*t, p) by {
                if out@.contains(p) {
                    let q = choose|q: int| 0 <= q < out@.len() && out@[q] == p;
                }
            }
        }
        return out;
    }
    let mut i: usize = 0;
    while i < t.sim_run_at.len()
        invariant
            i <= t.sim_run_at@.len(),
            out@ =~= t.sim_run_at@.subrange(0, i as int),
        decreases t.sim_run_at@.len() - i,
    {
        out.push(t.sim_run_at[i]);
        i += 1;
    }
    proof {
        assert(out@ =~= t.sim_run_at@);
    }
    out
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    fn s(x: &str) -> String {
        x.to_string()
    }

    #[test]
    fn equal_names_get_equal_numbers() {
        let names = [s("io"), s("log"), s("io"), s("net"), s("log")];
        let refs: Vec<&String> = names.iter().collect();
        let (x, ids) = names_of(&refs);
        assert_eq!(ids, vec![0, 1, 0, 2, 1]);
        assert_eq!(x.reps.len(), 3);
    }

    #[test]
    fn the_rules_give_the_relations() {
        let declared = [s("io")];
        let escapes = [(NodeId(1), s("io")), (NodeId(2), s("log"))];
        let std = [s("log")];
        let cp = [(HandlerId(1), s("log"))];
        let fa = [(NodeId(3), 0, s("io")), (NodeId(3), 0, s("log"))];
        let pe = [(NodeId(3), 0, s("io")), (NodeId(3), 1, s("log"))];
        let plain = THandler {
            effect: s("log"),
            sim_root: false,
        };
        let root = THandler {
            effect: s("log"),
            sim_root: true,
        };
        let t = EffTables {
            has_signature: true,
            library: true,
            started: true,
            no_runtime: true,
            declared_effect: &declared,
            escapes_at: &escapes,
            std_effects: &std,
            handlers: vec![&plain, &plain, &root],
            clause_performs: &cp,
            sim_run_at: &[NodeId(4)],
            fn_arg_effect: &fa,
            param_effect: &pe,
            fn_flow_effect: &[],
            flow_effect: &[],
        };
        let Some(h) = effect_rules(&t) else {
            panic!("the facts fit");
        };
        assert_eq!(h.unauthorized_effect, vec![(NodeId(2), s("log"))]);
        assert_eq!(h.unhandled_effect, vec![(NodeId(1), s("io"))]);
        assert_eq!(h.embedded_effect, vec![(NodeId(2), s("log"))]);
        assert_eq!(h.arg_effect_outside, vec![(NodeId(3), 0, s("log"))]);
        assert!(h.flow_effect_outside.is_empty());
        assert_eq!(h.root_handler_in_lib, vec![HandlerId(0)]);
        assert_eq!(h.sim_in_lib, vec![NodeId(4)]);
    }
}
