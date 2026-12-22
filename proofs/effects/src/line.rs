//! # Straight-line blocks
//!
//! A block with no `goto` has one annotation: the states `ss_line` that the
//! checker computes from `entry` with `post`. The examples state their
//! programs with straight-line blocks. These lemmas turn the rules of such a
//! block (`block_ok_line`) into `check`, and a broken rule into a rejection.

use vstd::prelude::*;
use super::model::*;
use super::checker::*;

verus! {

/// The rules of one instruction of a straight-line block: it is not a `goto`.
pub open spec fn instr_ok_line(prog: Prog, sig: Sig, ss: SS, i: Instr) -> bool {
    instr_ok(prog, sig, ss, i) && !(i is Goto)
}

/// The rules for a straight-line block, with the states `ss_line`.
pub open spec fn block_ok_line(prog: Prog, b: BlockId) -> bool {
    let blk = prog.blocks[b];
    &&& blk.code.len() > 0
    &&& blk.code.last() is Return
    &&& forall|j: int| 0 <= j < blk.sig.rets.len() ==> #[trigger] blk.sig.rets[j] < blk.sig.caps.len()
    &&& forall|pc: nat|
        pc < blk.code.len() ==> #[trigger] instr_ok_line(prog, blk.sig, ss_line(prog, b, pc), blk.code[pc as int])
}

/// The checker accepts a program whose blocks are all straight-line.
pub open spec fn check_line(prog: Prog) -> bool {
    &&& prog.blocks.contains_key(prog.main)
    &&& prog.blocks[prog.main].sig == (Sig {
        caps: Seq::empty(),
        rets: Seq::empty(),
        kmode: None,
        lins: Seq::empty(),
        rups: None,
        kept: Seq::empty(), stops: Seq::empty(), near: false,
    })
    &&& forall|b: BlockId| prog.blocks.contains_key(b) ==> #[trigger] block_ok_line(prog, b)
}

/// The annotation `ss_line` of a block.
pub open spec fn line_ann(prog: Prog, b: BlockId) -> Seq<SS> {
    Seq::new(prog.blocks[b].code.len(), |pc: int| ss_line(prog, b, pc as nat))
}

/// The annotation `ss_line` of each block.
pub open spec fn line_anns(prog: Prog) -> Map<BlockId, Seq<SS>> {
    Map::new(prog.blocks.dom(), |b: BlockId| line_ann(prog, b))
}

/// A straight-line block that keeps the rules has the annotation `ss_line`.
pub proof fn lemma_line_ann_ok(prog: Prog, b: BlockId)
    requires
        block_ok_line(prog, b),
    ensures
        ann_ok(prog, b, line_ann(prog, b)),
{
    let blk = prog.blocks[b];
    let a = line_ann(prog, b);
    assert forall|pc: int| 0 <= pc < a.len() implies #[trigger] instr_ok(prog, blk.sig, a[pc], blk.code[pc]) by {
        assert(instr_ok_line(prog, blk.sig, ss_line(prog, b, pc as nat), blk.code[pc]));
    }
    assert forall|pc: int| 0 <= pc < a.len() - 1 && !(blk.code[pc] is Goto) implies #[trigger] a[pc + 1] == post(
        prog,
        blk.sig,
        a[pc],
        blk.code[pc],
    ) by {
        assert(ss_line(prog, b, (pc + 1) as nat) == post(prog, blk.sig, ss_line(prog, b, pc as nat), blk.code[pc]));
    }
    assert forall|pc: int, i: int|
        0 <= pc < a.len() && blk.code[pc] is Goto && 0 <= i < blk.code[pc]->Goto_targets.len() implies #[trigger] blk.code[pc]->Goto_targets[i]
        < a.len() && flows(a[pc], a[blk.code[pc]->Goto_targets[i] as int]) by {
        assert(instr_ok_line(prog, blk.sig, ss_line(prog, b, pc as nat), blk.code[pc]));
    }
}

/// The annotation of a block with no `goto` is `ss_line`.
pub proof fn lemma_line_unique(prog: Prog, b: BlockId, a: Seq<SS>, pc: nat)
    requires
        ann_ok(prog, b, a),
        forall|q: int| 0 <= q < prog.blocks[b].code.len() ==> !(#[trigger] prog.blocks[b].code[q] is Goto),
        pc < a.len(),
    ensures
        a[pc as int] == ss_line(prog, b, pc),
    decreases pc,
{
    if pc > 0 {
        let q = (pc - 1) as int;
        lemma_line_unique(prog, b, a, (pc - 1) as nat);
        assert(!(prog.blocks[b].code[q] is Goto));
        assert(a[q + 1] == post(prog, prog.blocks[b].sig, a[q], prog.blocks[b].code[q]));
    }
}

/// A program whose blocks are straight-line and keep the rules is accepted,
/// and its annotation is `ss_line`.
pub proof fn lemma_check_line(prog: Prog)
    requires
        check_line(prog),
    ensures
        check(prog),
        forall|b: BlockId, pc: nat|
            prog.blocks.contains_key(b) && pc < prog.blocks[b].code.len() ==> #[trigger] ss_at(prog, b, pc)
                == ss_line(prog, b, pc),
{
    let w = line_anns(prog);
    assert forall|b: BlockId| #[trigger] prog.blocks.contains_key(b) implies w.contains_key(b) && ann_ok(prog, b, w[b]) by {
        assert(block_ok_line(prog, b));
        lemma_line_ann_ok(prog, b);
    }
    assert(anns_ok(prog, w));
    let anns = the_anns(prog);
    assert(anns_ok(prog, anns));
    assert forall|b: BlockId| prog.blocks.contains_key(b) implies #[trigger] block_ok(prog, b) by {
        assert(block_ok_line(prog, b));
    }
    assert forall|b: BlockId, pc: nat|
        prog.blocks.contains_key(b) && pc < prog.blocks[b].code.len() implies #[trigger] ss_at(prog, b, pc) == ss_line(
        prog,
        b,
        pc,
    ) by {
        let blk = prog.blocks[b];
        assert(block_ok_line(prog, b));
        assert(anns.contains_key(b) && ann_ok(prog, b, anns[b]));
        assert forall|q: int| 0 <= q < blk.code.len() implies !(#[trigger] blk.code[q] is Goto) by {
            assert(instr_ok_line(prog, blk.sig, ss_line(prog, b, q as nat), blk.code[q]));
        }
        lemma_line_unique(prog, b, anns[b], pc);
    }
}

/// A straight-line block that breaks a rule makes the checker reject the program.
pub proof fn lemma_reject_line(prog: Prog, b: BlockId)
    requires
        prog.blocks.contains_key(b),
        forall|q: int| 0 <= q < prog.blocks[b].code.len() ==> !(#[trigger] prog.blocks[b].code[q] is Goto),
        !block_ok_line(prog, b),
    ensures
        !check(prog),
{
    if check(prog) {
        let blk = prog.blocks[b];
        assert(block_ok(prog, b));
        let a = the_anns(prog)[b];
        assert forall|pc: nat| pc < blk.code.len() implies #[trigger] instr_ok_line(
            prog,
            blk.sig,
            ss_line(prog, b, pc),
            blk.code[pc as int],
        ) by {
            lemma_line_unique(prog, b, a, pc);
            assert(instr_ok(prog, blk.sig, a[pc as int], blk.code[pc as int]));
        }
        assert(block_ok_line(prog, b));
    }
}

/// A program whose blocks have an annotation `w` that keeps the rules is accepted.
pub proof fn lemma_check_anns(prog: Prog, w: Map<BlockId, Seq<SS>>)
    requires
        anns_ok(prog, w),
        prog.blocks.contains_key(prog.main),
        prog.blocks[prog.main].sig == (Sig {
            caps: Seq::empty(),
            rets: Seq::empty(),
            kmode: None,
            lins: Seq::empty(),
            rups: None,
            kept: Seq::empty(), stops: Seq::empty(), near: false,
        }),
        forall|b: BlockId| #[trigger] prog.blocks.contains_key(b) ==> {
            let blk = prog.blocks[b];
            &&& blk.code.len() > 0
            &&& blk.code.last() is Return
            &&& forall|j: int| 0 <= j < blk.sig.rets.len() ==> #[trigger] blk.sig.rets[j] < blk.sig.caps.len()
        },
    ensures
        check(prog),
{
    let anns = the_anns(prog);
    assert(anns_ok(prog, anns));
    assert forall|b: BlockId| prog.blocks.contains_key(b) implies #[trigger] block_ok(prog, b) by {}
}

} // verus!
