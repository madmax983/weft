//! The cell rules of an IR body (`docs/ir.md` 9.7, link step L0; track P
//! stage P3, part 2: V4, V5 and V6).
//!
//! The rules work on a small mirror of a body ([`CellBody`]): for each
//! block, the cell operations of its statements and terminator in order
//! ([`CellOp`]), its successors, and the kind of exit of its terminator. The
//! mirror also gives the cells at the entry and three flags for each local.
//!
//! The unverified code of `weft_ir::verify` computes a state for each block
//! that the entry reaches: the locals that have a cell on each path from the
//! entry to the start of the block (a must analysis). [`cell_errors`] then
//! checks that state and the rules with it. Its postcondition says that the
//! result is empty exactly when `spec_cells_ok` holds:
//!
//! - the state of the entry is in the cells at the entry, and for each block
//!   with a state, each successor has a state that is in the state at the
//!   end of the block (so the state is a valid must annotation);
//! - V4: at each use, the local has a cell in the state;
//! - V5: at each `Live`, the local has no cell in the state, or the local is
//!   a promoted temporary;
//! - V6: at an exit, each local with a cell in the state is a local that
//!   keeps its cell there.
//!
//! The lemma `lemma_path_sound` gives the meaning of V4 for each path: if
//! `spec_cells_ok` holds, then at each use on each path from the entry, the
//! local has a cell when the program runs the path (`lemma_use_has_cell`).
//! This is `bound_before_use` of the link.
//!
//! V5 and V6 are checked against the must state. So their meaning is: on
//! each path, the local of a `Live` with a cell has a cell on at least one
//! path. A `Live` or an exit where the local has a cell on some paths only
//! is not an error of these rules.
//!
//! `proofs/link` includes this file. `proofs/verify-all.sh` verifies it.

use vstd::prelude::*;

verus! {

/// One cell operation of a block, in the order of the block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CellOp {
    /// A use of the local: it must have a cell (V4).
    Use(usize),
    /// `Live` of the local: it must have no cell (V5), then it has one.
    Live(usize),
    /// The cell of the local ends.
    Kill(usize),
}

/// The kind of exit of a terminator, as the cell rules see it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExitClass {
    /// `Return`.
    Return,
    /// `UnwindExit`.
    Unwind,
    /// Each other terminator.
    Other,
}

/// The mirror of one block.
#[derive(Debug)]
pub struct CellBlock {
    /// The cell operations of the statements, then the uses of the
    /// terminator.
    pub ops: Vec<CellOp>,
    /// The successors: the normal edges and the unwind edge.
    pub succs: Vec<usize>,
    /// The kind of exit of the terminator.
    pub exit: ExitClass,
}

/// The mirror of one body. Each vector of flags has one entry for each
/// local. A state of the cells is a bit set: bit `l % 64` of word `l / 64`
/// is set when local `l` has a cell.
#[derive(Debug)]
pub struct CellBody {
    /// The entry block.
    pub entry: usize,
    /// The number of locals.
    pub locals: usize,
    /// The locals that have a cell at the entry, as a bit set.
    pub entry_cells: Vec<u64>,
    /// The locals whose `Live` can give a new cell when they have a cell
    /// (promoted temporaries).
    pub renew: Vec<bool>,
    /// The locals that can keep their cells at a `Return`.
    pub kept_return: Vec<bool>,
    /// The locals that can keep their cells at an `UnwindExit`.
    pub kept_unwind: Vec<bool>,
    /// The blocks.
    pub blocks: Vec<CellBlock>,
}

/// One broken cell rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CellError {
    /// V4: the local of a use in block `at` has no cell.
    NotLive {
        /// The block.
        at: usize,
        /// The local.
        local: usize,
    },
    /// V5: the local of a `Live` in block `at` has a cell.
    LiveTwice {
        /// The block.
        at: usize,
        /// The local.
        local: usize,
    },
    /// V6: the local has a cell at the exit of block `at`.
    Leaked {
        /// The block.
        at: usize,
        /// The local.
        local: usize,
    },
    /// The states of the blocks are not a valid must annotation at block
    /// `at` (`None`: at the entry, or the sizes of the mirror do not agree).
    /// This is an error of the analysis, not of the body.
    BadState {
        /// The block.
        block: Option<usize>,
    },
}

/// Local `l` has a cell in state `s`.
pub open spec fn spec_has(s: Seq<bool>, l: usize) -> bool {
    (l as int) < s.len() && s[l as int]
}

/// The state after operation `op`.
pub open spec fn spec_step(s: Seq<bool>, op: CellOp) -> Seq<bool> {
    match op {
        CellOp::Use(_) => s,
        CellOp::Live(l) => if (l as int) < s.len() {
            s.update(l as int, true)
        } else {
            s
        },
        CellOp::Kill(l) => if (l as int) < s.len() {
            s.update(l as int, false)
        } else {
            s
        },
    }
}

/// The state after the operations `ops`, from state `s`.
pub open spec fn spec_run(s: Seq<bool>, ops: Seq<CellOp>) -> Seq<bool>
    decreases ops.len(),
{
    if ops.len() == 0 {
        s
    } else {
        spec_step(spec_run(s, ops.drop_last()), ops.last())
    }
}

/// Each cell of `a` is a cell of `c`.
pub open spec fn spec_sub(a: Seq<bool>, c: Seq<bool>) -> bool {
    &&& a.len() == c.len()
    &&& forall|i: int| 0 <= i < a.len() && #[trigger] a[i] ==> c[i]
}

/// Operation `op` keeps V4 and V5 in state `s`.
pub open spec fn spec_op_ok(b: &CellBody, s: Seq<bool>, op: CellOp) -> bool {
    match op {
        CellOp::Use(l) => spec_has(s, l),
        CellOp::Live(l) => !spec_has(s, l) || b.renew@[l as int],
        CellOp::Kill(_) => true,
    }
}

/// Operation `j` of `ops`, from state `s`, keeps V4 and V5.
pub open spec fn spec_op_at(b: &CellBody, s: Seq<bool>, ops: Seq<CellOp>, j: int) -> bool {
    spec_op_ok(b, spec_run(s, ops.take(j)), ops[j])
}

/// The state `s` at an exit of kind `exit` keeps V6.
pub open spec fn spec_exit_ok(b: &CellBody, s: Seq<bool>, exit: ExitClass) -> bool {
    match exit {
        ExitClass::Return => forall|l: int| 0 <= l < s.len() && #[trigger] s[l] ==> b.kept_return@[l],
        ExitClass::Unwind => forall|l: int| 0 <= l < s.len() && #[trigger] s[l] ==> b.kept_unwind@[l],
        ExitClass::Other => true,
    }
}

/// Bit `j` of word `w` is set.
pub open spec fn spec_bit(w: u64, j: u64) -> bool {
    (w >> j) & 1u64 == 1u64
}

/// The state that the first `n` bits of the words `ws` give.
pub open spec fn spec_view(ws: Seq<u64>, n: nat) -> Seq<bool> {
    Seq::new(n, |i: int| spec_bit(ws[i / 64], (i % 64) as u64))
}

/// The number of words of a bit set of `n` locals.
pub open spec fn spec_words(n: nat) -> nat {
    ((n + 63) / 64) as nat
}

/// The cells at the entry.
pub open spec fn spec_entry(b: &CellBody) -> Seq<bool> {
    spec_view(b.entry_cells@, b.locals as nat)
}

/// The state of block `i` in annotation `ann`.
pub open spec fn spec_state(ann: Seq<Option<Seq<bool>>>, i: int) -> Seq<bool> {
    match ann[i] {
        Some(v) => v,
        None => Seq::empty(),
    }
}

/// The mirror has one flag of each kind for each local, and the entry has a
/// state that is in the cells at the entry.
pub open spec fn spec_sizes(b: &CellBody, ann: Seq<Option<Seq<bool>>>) -> bool {
    &&& b.renew@.len() == b.locals
    &&& b.kept_return@.len() == b.locals
    &&& b.kept_unwind@.len() == b.locals
    &&& b.entry_cells@.len() == spec_words(b.locals as nat)
    &&& ann.len() == b.blocks@.len()
    &&& (b.entry as int) < b.blocks@.len()
    &&& ann[b.entry as int] is Some
    &&& spec_sub(spec_state(ann, b.entry as int), spec_entry(b))
}

/// Successor `s` of a block with the state `out` at its end has a state in
/// `out`.
pub open spec fn spec_succ_ok(ann: Seq<Option<Seq<bool>>>, out: Seq<bool>, s: usize) -> bool {
    &&& (s as int) < ann.len()
    &&& ann[s as int] is Some
    &&& spec_sub(spec_state(ann, s as int), out)
}

/// Block `i` keeps the rules with its state, if it has one.
pub open spec fn spec_cell_block_ok(b: &CellBody, ann: Seq<Option<Seq<bool>>>, i: int) -> bool {
    ann[i] is Some ==> {
        let s = spec_state(ann, i);
        let blk = b.blocks@[i];
        let out = spec_run(s, blk.ops@);
        &&& s.len() == b.locals
        &&& forall|j: int| 0 <= j < blk.ops@.len() ==> #[trigger] spec_op_at(b, s, blk.ops@, j)
        &&& spec_exit_ok(b, out, blk.exit)
        &&& forall|k: int| 0 <= k < blk.succs@.len() ==> #[trigger] spec_succ_ok(ann, out, blk.succs@[k])
    }
}

/// The annotation `ann` is a valid must annotation of the cells, and the
/// body keeps V4, V5 and V6 with it.
pub open spec fn spec_cells_ok(b: &CellBody, ann: Seq<Option<Seq<bool>>>) -> bool {
    &&& spec_sizes(b, ann)
    &&& forall|i: int| 0 <= i < b.blocks@.len() ==> #[trigger] spec_cell_block_ok(b, ann, i)
}

// ---------------------------------------------------------------------------
// The meaning of V4 on the paths of the body
// ---------------------------------------------------------------------------

/// Block `p[k + 1]` is a successor of block `p[k]`.
pub open spec fn spec_edge_at(b: &CellBody, p: Seq<usize>, k: int) -> bool {
    &&& (p[k] as int) < b.blocks@.len()
    &&& b.blocks@[p[k] as int].succs@.contains(p[k + 1])
}

/// `p` is a path of blocks from the entry.
pub open spec fn spec_path(b: &CellBody, p: Seq<usize>) -> bool {
    &&& p.len() > 0
    &&& p[0] == b.entry
    &&& forall|k: int| 0 <= k < p.len() - 1 ==> #[trigger] spec_edge_at(b, p, k)
}

/// The cells at the start of the last block of path `p`, when the program
/// runs the path.
pub open spec fn spec_trace(b: &CellBody, p: Seq<usize>) -> Seq<bool>
    decreases p.len(),
{
    if p.len() <= 1 {
        spec_entry(b)
    } else {
        spec_run(spec_trace(b, p.drop_last()), b.blocks@[p[p.len() - 2] as int].ops@)
    }
}

/// A larger state stays larger after the same operations.
pub proof fn lemma_run_mono(a: Seq<bool>, c: Seq<bool>, ops: Seq<CellOp>)
    requires
        spec_sub(a, c),
    ensures
        spec_sub(spec_run(a, ops), spec_run(c, ops)),
    decreases ops.len(),
{
    if ops.len() > 0 {
        lemma_run_mono(a, c, ops.drop_last());
        let a0 = spec_run(a, ops.drop_last());
        let c0 = spec_run(c, ops.drop_last());
        let a1 = spec_run(a, ops);
        let c1 = spec_run(c, ops);
        assert forall|i: int| 0 <= i < a1.len() && #[trigger] a1[i] implies c1[i] by {
            match ops.last() {
                CellOp::Use(_) => {
                    assert(a0[i]);
                },
                CellOp::Live(l) => {
                    if i != l as int {
                        assert(a0[i]);
                    }
                },
                CellOp::Kill(l) => {
                    assert(a0[i]);
                },
            }
        }
    }
}

/// The operations keep the length of a state.
pub proof fn lemma_run_len(s: Seq<bool>, ops: Seq<CellOp>)
    ensures
        spec_run(s, ops).len() == s.len(),
    decreases ops.len(),
{
    if ops.len() > 0 {
        lemma_run_len(s, ops.drop_last());
    }
}

/// On each path from the entry, the last block has a state, and the state is
/// in the cells that the run of the path gives.
pub proof fn lemma_path_sound(b: &CellBody, ann: Seq<Option<Seq<bool>>>, p: Seq<usize>)
    requires
        spec_cells_ok(b, ann),
        spec_path(b, p),
    ensures
        (p.last() as int) < b.blocks@.len(),
        ann[p.last() as int] is Some,
        spec_sub(spec_state(ann, p.last() as int), spec_trace(b, p)),
    decreases p.len(),
{
    if p.len() > 1 {
        let q = p.drop_last();
        assert(spec_path(b, q)) by {
            assert(q[0] == p[0]);
            assert forall|k: int| 0 <= k < q.len() - 1 implies #[trigger] spec_edge_at(b, q, k) by {
                assert(spec_edge_at(b, p, k));
                assert(q[k] == p[k] && q[k + 1] == p[k + 1]);
            }
        }
        lemma_path_sound(b, ann, q);
        let i = q.last() as int;
        assert(q.last() == p[p.len() - 2]);
        assert(spec_edge_at(b, p, p.len() - 2));
        let blk = b.blocks@[i];
        assert(spec_cell_block_ok(b, ann, i));
        let s = spec_state(ann, i);
        let out = spec_run(s, blk.ops@);
        let k = choose|k: int| 0 <= k < blk.succs@.len() && blk.succs@[k] == p.last();
        assert(spec_succ_ok(ann, out, blk.succs@[k]));
        lemma_run_mono(s, spec_trace(b, q), blk.ops@);
        let t = spec_trace(b, p);
        assert(t == spec_run(spec_trace(b, q), blk.ops@));
        let a = spec_state(ann, p.last() as int);
        assert forall|x: int| 0 <= x < a.len() && #[trigger] a[x] implies t[x] by {
            assert(out[x]);
        }
    } else {
        assert(p.last() == b.entry);
    }
}

/// V4 on each path: if the rules hold, then at each use of the last block of
/// a path from the entry, the local has a cell when the program runs the
/// path and the operations of the block before the use.
pub proof fn lemma_use_has_cell(
    b: &CellBody,
    ann: Seq<Option<Seq<bool>>>,
    p: Seq<usize>,
    j: int,
    l: usize,
)
    requires
        spec_cells_ok(b, ann),
        spec_path(b, p),
        0 <= j < b.blocks@[p.last() as int].ops@.len(),
        b.blocks@[p.last() as int].ops@[j] == CellOp::Use(l),
    ensures
        spec_has(spec_run(spec_trace(b, p), b.blocks@[p.last() as int].ops@.take(j)), l),
{
    lemma_path_sound(b, ann, p);
    let i = p.last() as int;
    let ops = b.blocks@[i].ops@;
    assert(spec_cell_block_ok(b, ann, i));
    let s = spec_state(ann, i);
    assert(spec_op_at(b, s, ops, j));
    lemma_run_mono(s, spec_trace(b, p), ops.take(j));
}

// ---------------------------------------------------------------------------
// The bit sets
// ---------------------------------------------------------------------------

/// A set bit and a clear bit change only their own bit.
proof fn lemma_bits(w: u64, b: u64, j: u64)
    requires
        b < 64,
        j < 64,
    ensures
        spec_bit(w | (1u64 << b), j) == (j == b || spec_bit(w, j)),
        spec_bit(w & !(1u64 << b), j) == (j != b && spec_bit(w, j)),
{
    assert(((w | (1u64 << b)) >> j) & 1u64 == 1u64 <==> (j == b || (w >> j) & 1u64 == 1u64))
        by (bit_vector)
        requires
            b < 64,
            j < 64,
    ;
    assert(((w & !(1u64 << b)) >> j) & 1u64 == 1u64 <==> (j != b && (w >> j) & 1u64 == 1u64))
        by (bit_vector)
        requires
            b < 64,
            j < 64,
    ;
}

/// If no bit of `x` is outside `y`, each set bit of `x` is set in `y`.
proof fn lemma_bits_sub(x: u64, y: u64, j: u64)
    requires
        j < 64,
        x & !y == 0u64,
        spec_bit(x, j),
    ensures
        spec_bit(y, j),
{
    assert((x & !y == 0u64 && (x >> j) & 1u64 == 1u64) ==> (y >> j) & 1u64 == 1u64)
        by (bit_vector)
        requires
            j < 64,
    ;
}

/// Local `i` of `n` locals is in a word of the bit set.
proof fn lemma_word_index(i: int, n: int, w: int)
    requires
        0 <= i < n,
        w == (n + 63) / 64,
    ensures
        0 <= i / 64 < w,
        0 <= i % 64 < 64,
{
}

/// Two locals in one word with the same bit are the same local.
proof fn lemma_same_bit(x: int, i: int)
    requires
        0 <= x,
        0 <= i,
        x / 64 == i / 64,
        x % 64 == i % 64,
    ensures
        x == i,
{
}

/// Returns true if local `i` has a cell in the bit set `ws` of `n` locals.
fn get(ws: &[u64], Ghost(n): Ghost<nat>, i: usize) -> (r: bool)
    requires
        ws@.len() == spec_words(n),
        i < n,
    ensures
        r == spec_view(ws@, n)[i as int],
{
    proof {
        lemma_word_index(i as int, n as int, ws@.len() as int);
    }
    (ws[i / 64] >> ((i % 64) as u64)) & 1u64 == 1u64
}

/// Gives local `i` a cell (`on`) or ends its cell in the bit set `ws`.
fn put(ws: &mut Vec<u64>, Ghost(n): Ghost<nat>, i: usize, on: bool)
    requires
        old(ws)@.len() == spec_words(n),
        i < n,
    ensures
        final(ws)@.len() == old(ws)@.len(),
        spec_view(final(ws)@, n) == spec_view(old(ws)@, n).update(i as int, on),
{
    proof {
        lemma_word_index(i as int, n as int, ws@.len() as int);
    }
    let k = i / 64;
    let b = (i % 64) as u64;
    let w = ws[k];
    let nw = if on {
        w | (1u64 << b)
    } else {
        w & !(1u64 << b)
    };
    let ghost w0 = ws@;
    ws.set(k, nw);
    proof {
        let v0 = spec_view(w0, n);
        let v1 = spec_view(ws@, n);
        assert forall|x: int| 0 <= x < n implies v1[x] == v0.update(i as int, on)[x] by {
            lemma_word_index(x, n as int, w0.len() as int);
            if x / 64 == k as int {
                lemma_bits(w, b, (x % 64) as u64);
                if x != i as int {
                    if x % 64 == i % 64 {
                        lemma_same_bit(x, i as int);
                    }
                }
            }
        }
        assert(v1 =~= v0.update(i as int, on));
    };
}

/// Returns true only if each cell of `a` is a cell of `c`.
fn sub(a: &[u64], c: &[u64], Ghost(n): Ghost<nat>) -> (r: bool)
    requires
        a@.len() == spec_words(n),
        c@.len() == a@.len(),
    ensures
        r ==> spec_sub(spec_view(a@, n), spec_view(c@, n)),
{
    let mut k: usize = 0;
    while k < a.len()
        invariant
            k <= a@.len(),
            c@.len() == a@.len(),
            forall|q: int| 0 <= q < k ==> (#[trigger] a@[q]) & !c@[q] == 0u64,
        decreases a.len() - k,
    {
        if a[k] & !c[k] != 0u64 {
            return false;
        }
        k += 1;
    }
    proof {
        let va = spec_view(a@, n);
        let vc = spec_view(c@, n);
        assert forall|x: int| 0 <= x < va.len() && #[trigger] va[x] implies vc[x] by {
            lemma_word_index(x, n as int, a@.len() as int);
            let q = x / 64;
            assert(a@[q] & !c@[q] == 0u64);
            lemma_bits_sub(a@[q], c@[q], (x % 64) as u64);
        }
    }
    true
}

/// Returns a copy of `v`.
fn copy_words(v: &[u64]) -> (r: Vec<u64>)
    ensures
        r@ == v@,
{
    let mut r: Vec<u64> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant
            i <= v@.len(),
            r@ == v@.take(i as int),
        decreases v.len() - i,
    {
        r.push(v[i]);
        proof {
            assert(v@.take(i + 1) =~= v@.take(i as int).push(v@[i as int]));
        }
        i += 1;
    }
    proof {
        assert(v@.take(v@.len() as int) =~= v@);
    }
    r
}

// ---------------------------------------------------------------------------
// The checker
// ---------------------------------------------------------------------------

/// The state after the first `j + 1` operations is the step of operation
/// `j` from the state after the first `j`.
proof fn lemma_run_take(s: Seq<bool>, ops: Seq<CellOp>, j: int)
    requires
        0 <= j < ops.len(),
    ensures
        spec_run(s, ops.take(j + 1)) == spec_step(spec_run(s, ops.take(j)), ops[j]),
{
    assert(ops.take(j + 1).drop_last() =~= ops.take(j));
}

/// The flags of the mirror have one entry for each local.
pub open spec fn spec_flags(b: &CellBody) -> bool {
    &&& b.renew@.len() == b.locals
    &&& b.kept_return@.len() == b.locals
    &&& b.kept_unwind@.len() == b.locals
    &&& b.entry_cells@.len() == spec_words(b.locals as nat)
}

/// Checks V4, V5 and V6 in block `x` from the state `cur`. At the end `cur`
/// is the state at the end of the block.
fn check_block(b: &CellBody, x: usize, cur: &mut Vec<u64>, out: &mut Vec<CellError>)
    requires
        spec_flags(b),
        x < b.blocks@.len(),
        old(cur)@.len() == spec_words(b.locals as nat),
    ensures
        final(cur)@.len() == old(cur)@.len(),
        spec_view(final(cur)@, b.locals as nat) == spec_run(
            spec_view(old(cur)@, b.locals as nat),
            b.blocks@[x as int].ops@,
        ),
        final(out)@.len() >= old(out)@.len(),
        final(out)@.len() == 0 ==> {
            &&& forall|j: int|
                0 <= j < b.blocks@[x as int].ops@.len() ==> #[trigger] spec_op_at(
                    b,
                    spec_view(old(cur)@, b.locals as nat),
                    b.blocks@[x as int].ops@,
                    j,
                )
            &&& spec_exit_ok(b, spec_view(final(cur)@, b.locals as nat), b.blocks@[x as int].exit)
        },
{
    let n = b.locals;
    let blk = &b.blocks[x];
    let ghost s0 = spec_view(cur@, n as nat);
    let ghost ops = blk.ops@;
    let ghost out0 = out@.len();
    let mut j: usize = 0;
    while j < blk.ops.len()
        invariant
            spec_flags(b),
            n == b.locals,
            blk == b.blocks@[x as int],
            ops == blk.ops@,
            s0.len() == n,
            cur@.len() == spec_words(n as nat),
            j <= ops.len(),
            spec_view(cur@, n as nat) == spec_run(s0, ops.take(j as int)),
            out@.len() >= out0,
            out@.len() == 0 ==> forall|k: int| 0 <= k < j ==> #[trigger] spec_op_at(b, s0, ops, k),
        decreases blk.ops.len() - j,
    {
        let op = blk.ops[j];
        proof {
            lemma_run_len(s0, ops.take(j as int));
        }
        let ok = match op {
            CellOp::Use(l) => l < n && get(cur, Ghost(n as nat), l),
            CellOp::Live(l) => !(l < n && get(cur, Ghost(n as nat), l)) || b.renew[l],
            CellOp::Kill(_) => true,
        };
        if !ok {
            match op {
                CellOp::Use(l) => out.push(CellError::NotLive { at: x, local: l }),
                CellOp::Live(l) => out.push(CellError::LiveTwice { at: x, local: l }),
                CellOp::Kill(_) => {},
            }
        }
        proof {
            assert(ok == spec_op_at(b, s0, ops, j as int));
            if out@.len() == 0 {
                assert forall|k: int| 0 <= k < j + 1 implies #[trigger] spec_op_at(b, s0, ops, k) by {
                    if k == j as int {
                        assert(ok);
                    }
                }
            }
            lemma_run_take(s0, ops, j as int);
        }
        match op {
            CellOp::Live(l) => {
                if l < n {
                    put(cur, Ghost(n as nat), l, true);
                }
            },
            CellOp::Kill(l) => {
                if l < n {
                    put(cur, Ghost(n as nat), l, false);
                }
            },
            CellOp::Use(_) => {},
        }
        j += 1;
    }
    proof {
        assert(ops.take(ops.len() as int) =~= ops);
        lemma_run_len(s0, ops);
    }
    let ghost end = spec_view(cur@, n as nat);
    let exit = blk.exit;
    let ghost before = out@.len();
    let ghost mut exit_ok = true;
    // Only a `Return` or an `UnwindExit` has a check of V6.
    let check = !matches!(exit, ExitClass::Other);
    let mut l: usize = 0;
    while check && l < n
        invariant
            check == !(exit is Other),
            spec_flags(b),
            n == b.locals,
            cur@.len() == spec_words(n as nat),
            spec_view(cur@, n as nat) == end,
            end.len() == n,
            l <= n,
            out@.len() >= before,
            exit_ok ==> out@.len() == before,
            !exit_ok ==> out@.len() > before,
            exit_ok <==> forall|y: int| 0 <= y < l && #[trigger] end[y] ==> match exit {
                ExitClass::Return => b.kept_return@[y],
                ExitClass::Unwind => b.kept_unwind@[y],
                ExitClass::Other => true,
            },
        decreases n - l,
    {
        let kept = match exit {
            ExitClass::Return => b.kept_return[l],
            ExitClass::Unwind => b.kept_unwind[l],
            ExitClass::Other => true,
        };
        if !kept && get(cur, Ghost(n as nat), l) {
            out.push(CellError::Leaked { at: x, local: l });
            proof {
                exit_ok = false;
            };
        }
        l += 1;
    }
    proof {
        if out@.len() == 0 {
            assert(exit_ok);
            match exit {
                ExitClass::Return => {
                    assert forall|y: int| 0 <= y < end.len() && #[trigger] end[y] implies b.kept_return@[y] by {}
                },
                ExitClass::Unwind => {
                    assert forall|y: int| 0 <= y < end.len() && #[trigger] end[y] implies b.kept_unwind@[y] by {}
                },
                ExitClass::Other => {},
            }
        }
    };
}

/// The facts that each step of [`cell_errors`] keeps.
pub open spec fn spec_walk(
    b: &CellBody,
    roots: Seq<Option<Vec<u64>>>,
    ann: Seq<Option<Seq<bool>>>,
    seen: Seq<bool>,
) -> bool {
    &&& spec_flags(b)
    &&& roots.len() == b.blocks@.len()
    &&& ann.len() == b.blocks@.len()
    &&& seen.len() == b.blocks@.len()
    &&& forall|i: int|
        0 <= i < roots.len() && #[trigger] roots[i] is Some ==> ann[i] == Some(
            spec_view(roots[i].unwrap()@, b.locals as nat),
        ) && roots[i].unwrap()@.len() == spec_words(b.locals as nat)
    &&& forall|i: int| 0 <= i < ann.len() && #[trigger] ann[i] is Some ==> ann[i].unwrap().len() == b.locals
    &&& spec_sizes(b, ann)
}

/// An annotation that only adds states keeps the rules of a block.
proof fn lemma_grow(b: &CellBody, a: Seq<Option<Seq<bool>>>, c: Seq<Option<Seq<bool>>>, i: int)
    requires
        a.len() == c.len(),
        0 <= i < a.len(),
        i < b.blocks@.len(),
        a[i] is Some,
        forall|q: int| 0 <= q < a.len() && #[trigger] a[q] is Some ==> c[q] == a[q],
        spec_cell_block_ok(b, a, i),
    ensures
        spec_cell_block_ok(b, c, i),
{
    {
        {
            let blk = b.blocks@[i];
            let out = spec_run(spec_state(a, i), blk.ops@);
            assert(spec_state(c, i) == spec_state(a, i));
            assert forall|k: int| 0 <= k < blk.succs@.len() implies #[trigger] spec_succ_ok(
                c,
                out,
                blk.succs@[k],
            ) by {
                assert(spec_succ_ok(a, out, blk.succs@[k]));
                let t = blk.succs@[k] as int;
                assert(a[t] is Some);
                assert(c[t] == a[t]);
            }
        }
    }
}

/// The broken cell rules of body `b` (V4, V5, V6).
///
/// `roots` gives the state
/// at the start of some blocks (at least the entry and each block with more
/// than one edge in); the check computes the state of each other block that
/// a root reaches from the state at the end of its predecessor. If the result
/// is empty, the states are a valid must annotation and the body keeps the
/// rules with it.
pub fn cell_errors(b: &CellBody, roots: &[Option<Vec<u64>>]) -> (r: Vec<CellError>)
    ensures
        r@.len() == 0 ==> exists|ann: Seq<Option<Seq<bool>>>| spec_cells_ok(b, ann),
{
    let n = b.locals;
    let nb = b.blocks.len();
    let mut out: Vec<CellError> = Vec::new();
    let w = if n % 64 == 0 {
        n / 64
    } else {
        n / 64 + 1
    };
    assert(w == spec_words(n as nat));
    if b.renew.len() != n || b.kept_return.len() != n || b.kept_unwind.len() != n
        || b.entry_cells.len() != w || roots.len() != nb || b.entry >= nb {
        out.push(CellError::BadState { block: None });
        return out;
    }
    let mut i: usize = 0;
    while i < nb
        invariant
            i <= nb,
            nb == roots@.len(),
            forall|q: int| 0 <= q < i && #[trigger] roots@[q] is Some ==> roots@[q].unwrap()@.len() == w,
        decreases nb - i,
    {
        if let Some(s) = &roots[i] {
            if s.len() != w {
                out.push(CellError::BadState { block: Some(i) });
                return out;
            }
        }
        i += 1;
    }
    let entry_ok = match &roots[b.entry] {
        Some(s) => sub(s, &b.entry_cells, Ghost(n as nat)),
        None => false,
    };
    if !entry_ok {
        out.push(CellError::BadState { block: None });
        return out;
    }
    let ghost mut ann: Seq<Option<Seq<bool>>> = Seq::new(
        nb as nat,
        |q: int|
            match roots@[q] {
                Some(v) => Some(spec_view(v@, n as nat)),
                None => None,
            },
    );
    let ghost mut done: Seq<bool> = Seq::new(nb as nat, |q: int| false);
    let mut seen: Vec<bool> = Vec::new();
    let mut i: usize = 0;
    while i < nb
        invariant
            i <= nb,
            seen@.len() == i,
            forall|q: int| 0 <= q < i ==> !(#[trigger] seen@[q]),
        decreases nb - i,
    {
        seen.push(false);
        i += 1;
    }
    proof {
        assert(spec_walk(b, roots@, ann, seen@));
    }
    let mut budget: usize = nb;
    let mut r: usize = 0;
    while r < nb
        invariant
            nb == b.blocks@.len(),
            n == b.locals,
            w == spec_words(n as nat),
            r <= nb,
            done.len() == nb,
            spec_walk(b, roots@, ann, seen@),
            forall|q: int| 0 <= q < nb && #[trigger] seen@[q] ==> roots@[q] is None && ann[q] is Some,
            forall|q: int|
                0 <= q < nb && #[trigger] ann[q] is Some ==> roots@[q] is Some || seen@[q],
            out@.len() == 0 ==> forall|q: int|
                0 <= q < nb && #[trigger] done[q] ==> ann[q] is Some && spec_cell_block_ok(
                    b,
                    ann,
                    q,
                ),
            out@.len() == 0 ==> forall|q: int|
                0 <= q < nb && #[trigger] ann[q] is Some ==> done[q] || (roots@[q] is Some && q
                    >= r),
        decreases nb - r,
    {
        if let Some(st) = &roots[r] {
            let mut stack: Vec<(usize, Vec<u64>)> = Vec::new();
            stack.push((r, copy_words(st)));
            proof {
                assert(stack@[0].0 == r);
                if out@.len() == 0 {
                    assert forall|q: int| 0 <= q < nb && #[trigger] ann[q] is Some implies done[q] || (
                    roots@[q] is Some && q > r) || exists|k: int|
                        0 <= k < stack@.len() && stack@[k].0 == q by {
                        if q == r as int {
                            assert(stack@[0].0 == q);
                        }
                    }
                }
            }
            while !stack.is_empty()
                invariant
                    nb == b.blocks@.len(),
                    n == b.locals,
                    w == spec_words(n as nat),
                    r < nb,
                    done.len() == nb,
                    spec_walk(b, roots@, ann, seen@),
                    forall|q: int| 0 <= q < nb && #[trigger] seen@[q] ==> roots@[q] is None && ann[q] is Some,
                    forall|q: int|
                        0 <= q < nb && #[trigger] ann[q] is Some ==> roots@[q] is Some || seen@[q],
                    forall|k: int|
                        0 <= k < stack@.len() ==> (#[trigger] stack@[k]).0 < nb && ann[stack@[k].0 as int]
                            == Some(spec_view(stack@[k].1@, n as nat)) && stack@[k].1@.len() == w,
                    out@.len() == 0 ==> forall|q: int|
                        0 <= q < nb && #[trigger] done[q] ==> ann[q] is Some && spec_cell_block_ok(
                            b,
                            ann,
                            q,
                        ),
                    out@.len() == 0 ==> forall|q: int|
                        0 <= q < nb && #[trigger] ann[q] is Some ==> done[q] || (roots@[q] is Some
                            && q > r) || exists|k: int| 0 <= k < stack@.len() && stack@[k].0 == q,
                decreases stack.len() + 2 * budget,
            {
                let ghost m0 = stack.len() + 2 * budget;
                let ghost st0 = stack@;
                if let Some((x, mut cur)) = stack.pop() {
                proof {
                    assert(st0[st0.len() - 1] == (x, cur));
                    assert forall|k: int| 0 <= k < stack@.len() implies stack@[k] == st0[k] by {}
                }
                let ghost s0 = spec_view(cur@, n as nat);
                let ghost out0 = out@.len();
                check_block(b, x, &mut cur, &mut out);
                let ghost s1 = spec_view(cur@, n as nat);
                let ghost out1 = out@.len();
                let blk = &b.blocks[x];
                let ghost ann0 = ann;
                let ghost stack0 = stack@;
                let mut k: usize = 0;
                while k < blk.succs.len()
                    invariant
                        nb == b.blocks@.len(),
                        n == b.locals,
                        w == spec_words(n as nat),
                        x < nb,
                        blk == b.blocks@[x as int],
                        cur@.len() == w,
                        spec_view(cur@, n as nat) == s1,
                        s1.len() == n,
                        k <= blk.succs@.len(),
                        done.len() == nb,
                        spec_walk(b, roots@, ann, seen@),
                        ann.len() == ann0.len(),
                        forall|q: int| 0 <= q < nb && #[trigger] ann0[q] is Some ==> ann[q] == ann0[q],
                        forall|q: int| 0 <= q < nb && #[trigger] seen@[q] ==> roots@[q] is None && ann[q] is Some,
                        forall|q: int|
                            0 <= q < nb && #[trigger] ann[q] is Some ==> roots@[q] is Some || seen@[q],
                        forall|q: int|
                            0 <= q < nb && #[trigger] ann[q] is Some && ann0[q] is None ==> exists|
                                j: int,
                            | stack0.len() <= j < stack@.len() && stack@[j].0 == q,
                        stack@.len() >= stack0.len(),
                        forall|j: int| 0 <= j < stack0.len() ==> #[trigger] stack@[j] == stack0[j],
                        forall|j: int|
                            0 <= j < stack@.len() ==> (#[trigger] stack@[j]).0 < nb && ann[stack@[j].0 as int]
                                == Some(spec_view(stack@[j].1@, n as nat)) && stack@[j].1@.len() == w,
                        stack@.len() + 2 * budget < m0,
                        out@.len() >= out1,
                        out1 >= out0,
                        out@.len() == 0 ==> forall|j: int|
                            0 <= j < k ==> #[trigger] spec_succ_ok(ann, s1, blk.succs@[j]),
                    decreases blk.succs.len() - k,
                {
                    let t = blk.succs[k];
                    let ghost annk = ann;
                    let ghost stk = stack@;
                    if t >= nb {
                        out.push(CellError::BadState { block: Some(x) });
                    } else if let Some(ts) = &roots[t] {
                        if !sub(ts, &cur, Ghost(n as nat)) {
                            out.push(CellError::BadState { block: Some(x) });
                        }
                    } else if seen[t] || budget == 0 {
                        out.push(CellError::BadState { block: Some(x) });
                    } else {
                        seen.set(t, true);
                        proof {
                            ann = ann.update(t as int, Some(s1));
                        }
                        budget -= 1;
                        stack.push((t, copy_words(&cur)));
                        proof {
                            assert(stack@[stack@.len() - 1].0 == t);
                            assert forall|j: int| 0 <= j < stk.len() implies #[trigger] stack@[j] == stk[j] by {}
                            assert forall|q: int|
                                0 <= q < nb && #[trigger] ann[q] is Some && ann0[q] is None implies exists|
                                    j: int,
                                | stack0.len() <= j < stack@.len() && stack@[j].0 == q by {
                                if q == t as int {
                                    assert(stack@[stack@.len() - 1].0 == q);
                                } else {
                                    assert(annk[q] is Some);
                                    let j = choose|j: int| stack0.len() <= j < stk.len() && stk[j].0 == q;
                                    assert(stack@[j] == stk[j]);
                                }
                            }
                        };
                    }
                    proof {
                        if out@.len() == 0 {
                            assert(spec_succ_ok(ann, s1, t));
                            assert forall|j: int| 0 <= j < k + 1 implies #[trigger] spec_succ_ok(
                                ann,
                                s1,
                                blk.succs@[j],
                            ) by {
                                if j < k as int {
                                    assert(spec_succ_ok(annk, s1, blk.succs@[j]));
                                    let u = blk.succs@[j] as int;
                                    assert(annk[u] is Some);
                                }
                            }
                        }
                    }
                    k += 1;
                }
                proof {
                    if out@.len() == 0 {
                        assert(ann[x as int] == Some(s0));
                        assert(spec_cell_block_ok(b, ann, x as int));
                        assert forall|q: int| 0 <= q < nb && #[trigger] done[q] implies ann[q] is Some
                            && spec_cell_block_ok(b, ann, q) by {
                            lemma_grow(b, ann0, ann, q);
                        }
                        done = done.update(x as int, true);
                        assert forall|q: int|
                            0 <= q < nb && #[trigger] ann[q] is Some implies done[q] || (
                            roots@[q] is Some && q > r) || exists|j: int|
                                0 <= j < stack@.len() && stack@[j].0 == q by {
                            if ann0[q] is Some && q != x as int && !done[q] && !(roots@[q] is Some
                                && q > r) {
                                let j = choose|j: int| 0 <= j < st0.len() && st0[j].0 == q;
                                assert(j < st0.len() - 1);
                                assert(stack@[j] == stack0[j]);
                            }
                        }
                    }
                };
                }
            }
        }
        r += 1;
    }
    proof {
        if out@.len() == 0 {
            assert forall|q: int| 0 <= q < b.blocks@.len() implies #[trigger] spec_cell_block_ok(
                b,
                ann,
                q,
            ) by {
                if ann[q] is Some {
                    assert(done[q]);
                }
            }
            assert(spec_cells_ok(b, ann));
        }
    }
    out
}

} // verus!
#[cfg(test)]
mod tests {
    use super::*;

    fn blk(ops: Vec<CellOp>, succs: Vec<usize>, exit: ExitClass) -> CellBlock {
        CellBlock { ops, succs, exit }
    }

    /// `_0` is the return local and has a cell at the entry. bb0 makes a cell
    /// of `_1`, uses it, ends it and goes to bb1, which returns. Only the
    /// entry is a root.
    fn good() -> (CellBody, Vec<Option<Vec<u64>>>) {
        let b = CellBody {
            entry: 0,
            locals: 3,
            entry_cells: vec![0b001],
            renew: vec![false, false, true],
            kept_return: vec![true, false, false],
            kept_unwind: vec![false, false, true],
            blocks: vec![
                blk(
                    vec![CellOp::Live(1), CellOp::Use(1), CellOp::Kill(1)],
                    vec![1],
                    ExitClass::Other,
                ),
                blk(vec![CellOp::Use(0)], vec![], ExitClass::Return),
            ],
        };
        (b, vec![Some(vec![0b001]), None])
    }

    #[test]
    fn a_body_with_good_cells_has_no_error() {
        let (b, roots) = good();
        assert!(cell_errors(&b, &roots).is_empty());
        let roots = vec![Some(vec![0b001]), Some(vec![0b001])];
        assert!(cell_errors(&b, &roots).is_empty());
    }

    #[test]
    fn each_broken_rule_is_reported() {
        let (mut b, roots) = good();
        b.blocks[0].ops.remove(0);
        assert_eq!(
            cell_errors(&b, &roots),
            vec![CellError::NotLive { at: 0, local: 1 }]
        );
        let (mut b, roots) = good();
        b.blocks[0].ops.insert(1, CellOp::Live(1));
        assert_eq!(
            cell_errors(&b, &roots),
            vec![CellError::LiveTwice { at: 0, local: 1 }]
        );
        let (mut b, roots) = good();
        b.blocks[0].ops.pop();
        assert_eq!(
            cell_errors(&b, &roots),
            vec![CellError::Leaked { at: 1, local: 1 }]
        );
    }

    #[test]
    fn a_promoted_temporary_can_get_live_again_and_keep_its_cell_at_unwind() {
        let (mut b, roots) = good();
        b.blocks[0].ops = vec![CellOp::Live(2), CellOp::Live(2)];
        b.blocks[0].succs = vec![];
        b.blocks[0].exit = ExitClass::Unwind;
        b.kept_unwind[0] = true;
        assert!(cell_errors(&b, &roots).is_empty());
    }

    #[test]
    fn a_state_that_does_not_hold_is_an_error() {
        let (b, mut roots) = good();
        roots[1] = Some(vec![0b011]);
        assert_eq!(
            cell_errors(&b, &roots),
            vec![
                CellError::BadState { block: Some(0) },
                CellError::Leaked { at: 1, local: 1 }
            ]
        );
        let (b, mut roots) = good();
        roots[0] = Some(vec![0b011]);
        assert_eq!(
            cell_errors(&b, &roots),
            vec![CellError::BadState { block: None }]
        );
        // A block that is not a root has one edge in.
        let (mut b, roots) = good();
        b.blocks[0].succs = vec![1, 1];
        assert_eq!(
            cell_errors(&b, &roots),
            vec![CellError::BadState { block: Some(0) }]
        );
    }
}
