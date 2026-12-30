//! The effects check of track P stage L4 on the corpus
//! (`docs/plan/core-ir.md`, "L4 part 3 as built").
//!
//! For each component of each corpus program in scope, the glue of sema
//! (`weft_sema::factgen::eff_embed::eff_mirrors`) builds a mirror program
//! of each body (the entry body, each closure body and each clause body)
//! from the facts. The verified check (`weft_verified::eff_embed::eff_check`)
//! must accept the mirror of each body in the fragment that the checker
//! accepts for W0601, W0602, W0501 (and W0302, W0502: `use_after_move`) and
//! W0503. Then `thm_eff_link` of `proofs/link` applies to the mirror. The
//! test prints the coverage, the reasons for the bodies out of the fragment,
//! and the bodies that the checker rejects and the check also rejects.
//!
//! Each mirror that the check accepts must also pass the translation
//! validation (`weft_verified::eff_refine::eff_refines`): it holds the
//! linear values and the continuation state of the facts of the checker.
//! The tokens of the mirror (affine values and `once` values) decide
//! W0302, W0502 and W0503 for most variables; the test counts the uses with
//! a token. A use of a linear value consumes its slot: the model decides
//! W0302 and W0502 for the linear values with a slot; the test counts the
//! uses with a slot. The certificate checks the other pairs on the facts
//! (`weft_verified::eff_refine::eff_moves_rest`). Each
//! body that the checker rejects and whose mirror passes the check and the
//! validation must fail `eff_moves_rest`: no error of the checker is outside the
//! certificate.
//!
//! The mutations change a mirror as a wrong glue or a wrong checker would.
//! The check must find each change. The losses keep the rules of the model
//! and lose a fact of the checker: the translation validation must find
//! each one.

#![allow(clippy::unwrap_used, clippy::expect_used)]

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};

use weft_check::check_source;
use weft_check::proof::{EFF_MOVES_FAILS, EFF_REFINE_FAILS, EFF_REST_FAILS};
use weft_facts::NodeId;
use weft_sema::factgen::eff_embed::{eff_mirrors, eff_refinement, w0504_rejects, EffMirror};
use weft_sema::Options;
use weft_verified::eff_embed::{
    eff_check, EffAnn, EffBlock, EffInstr, EffNode, EffProg, EffSig, OpMode,
};
use weft_verified::eff_refine::{eff_moves_rest, eff_refines, eff_rest, flow_wf, moves_multi};

/// The effect with one `once` operation in a mirror.
const EFF_ONCE: usize = 0;
/// The effect with one `multi` operation in a mirror.
const EFF_MULTI: usize = 1;
/// The effect with a `once` and a `multi` operation in a mirror: the
/// handler of a local `handle` with a `multi` operation.
const EFF_MIXED: usize = 3;

/// The nodes where the checker finds W0601, W0602, W0501 (and W0302,
/// W0502) or W0503 in facts `f`.
fn effect_violations(f: &weft_facts::FnFacts) -> BTreeSet<NodeId> {
    let r = weft_check::rules::try_check(f).expect("the facts are well formed");
    let v = &r.violations;
    v.unconsumed
        .iter()
        .chain(&v.overwritten)
        .chain(&v.abort_unhandled)
        .chain(&v.use_after_move)
        .chain(&v.live_across_multi)
        .map(|&(_, p)| p)
        .collect()
}

/// A callee with the row `caps` and the linear parameters `lins`: it
/// consumes each parameter, then returns. Returns its block.
fn add_stub(p: &mut EffProg, caps: &[usize], lins: &[bool]) -> usize {
    let n = lins.len();
    let ann = |j: usize| EffAnn {
        env: caps.to_vec(),
        lin: lins
            .iter()
            .enumerate()
            .map(|(s, &oa)| (s >= j).then_some(oa))
            .collect(),
        k: false,
    };
    let mut nodes: Vec<EffNode> = (0..n)
        .map(|j| EffNode {
            instr: EffInstr::Consume { slot: j },
            succ: vec![j + 1],
            ann: ann(j),
        })
        .collect();
    nodes.push(EffNode {
        instr: EffInstr::Return,
        succ: Vec::new(),
        ann: ann(n),
    });
    p.blocks.push(EffBlock {
        sig: EffSig {
            caps: caps.to_vec(),
            rets: Vec::new(),
            kmode: None,
            lins: lins.to_vec(),
            rups: None,
            kept: Vec::new(),
            stops: Vec::new(),
            near: false,
        },
        nslots: n,
        nodes,
    });
    p.blocks.len() - 1
}

/// A copy of instruction `i` when it is a call.
fn call_of(i: &EffInstr) -> Option<EffInstr> {
    match i {
        EffInstr::Call { block, caps, moves } => Some(EffInstr::Call {
            block: *block,
            caps: caps.clone(),
            moves: moves.clone(),
        }),
        _ => None,
    }
}

/// The body block of a mirror.
fn body(m: &mut EffMirror) -> &mut EffBlock {
    &mut m.prog.blocks[m.block]
}

/// A dropped consume: a call of the body no longer takes a linear value
/// (its callee does not take it). The value is still live after the call.
fn drop_a_consume(m: &mut EffMirror) -> bool {
    let b = m.block;
    for n in 0..m.prog.blocks[b].nodes.len() {
        let Some(EffInstr::Call { block, caps, moves }) = call_of(&m.prog.blocks[b].nodes[n].instr)
        else {
            continue;
        };
        if moves.is_empty() {
            continue;
        }
        let callee = &m.prog.blocks[block].sig;
        let callee = (callee.caps.clone(), callee.lins.clone());
        let stub = add_stub(&mut m.prog, &callee.0, &callee.1[1..]);
        body(m).nodes[n].instr = EffInstr::Call {
            block: stub,
            caps,
            moves: moves[1..].to_vec(),
        };
        return true;
    }
    false
}

/// A false resume: a node of the body that is not a resume becomes one
/// where the continuation is not there (no clause, or a `once`
/// continuation that a resume before it used).
fn add_a_false_resume(m: &mut EffMirror) -> bool {
    let nodes = &mut body(m).nodes;
    let target = (0..nodes.len()).find(|&n| {
        !nodes[n].ann.k
            && !matches!(nodes[n].instr, EffInstr::Resume | EffInstr::Return)
            && !matches!(&nodes[n].instr, EffInstr::Call { moves, .. } if !moves.is_empty())
    });
    let Some(n) = target else {
        return false;
    };
    nodes[n].instr = EffInstr::Resume;
    true
}

/// A missed live value: the annotation of a node no longer has a linear
/// value that is live there (a wrong `live_linear`).
fn forget_a_live_value(m: &mut EffMirror) -> bool {
    for node in &mut body(m).nodes {
        if let Some(x) = node.ann.lin.iter_mut().find(|x| x.is_some()) {
            *x = None;
            return true;
        }
    }
    false
}

/// A missed `on abort`: a linear value with an `on abort` handler that is
/// live (and not taken) at a call that can abort gets no handler, in the
/// whole body (each acquire, each annotation and each callee that takes it).
fn drop_an_on_abort(m: &mut EffMirror) -> bool {
    let b = m.block;
    let env = m.prog.blocks[b].sig.caps.clone();
    drop_on_abort_in(m, b, &|c| env.get(c) == Some(&0))
}

/// A missed `on abort` in a handled body whose clause can stop an abort:
/// a linear value of the handled body (not one that the `handle` moves
/// into it) with an `on abort` handler that is live (and not taken) at a
/// call that performs the operation of the handler (the last capability
/// of the block) gets no handler (a wrong frame of a value, or a glue
/// that forgets the abort to a local handler).
fn drop_an_on_abort_in_a_handled_body(m: &mut EffMirror) -> bool {
    for hb in m.handled.clone() {
        let local = m.prog.blocks[hb].sig.caps.len() - 1;
        if drop_on_abort_in(m, hb, &|c| c == local) {
            return true;
        }
    }
    false
}

/// A handled body loses its kept slots, where a value with no `on abort`
/// is live in a kept slot at a call that passes up a capability and does
/// not take the value: the call then needs `on abort` for the value.
fn drop_a_kept_slot(m: &mut EffMirror) -> bool {
    drop_kept_or_stops(m, false)
}

/// As [`drop_a_kept_slot`], but the handled body loses its stop
/// capabilities: the call then passes up a capability that is not a stop
/// capability.
fn drop_a_stop_capability(m: &mut EffMirror) -> bool {
    drop_kept_or_stops(m, true)
}

/// The change of [`drop_a_kept_slot`] (or of [`drop_a_stop_capability`],
/// with `stops`).
fn drop_kept_or_stops(m: &mut EffMirror, stops: bool) -> bool {
    for hb in m.handled.clone() {
        let blk = &m.prog.blocks[hb];
        let kept = |s: usize| blk.sig.kept.get(s).copied().unwrap_or(false);
        let hit = blk.nodes.iter().any(|nd| {
            let EffInstr::Call { caps, moves, .. } = &nd.instr else {
                return false;
            };
            !caps.is_empty()
                && (0..nd.ann.lin.len())
                    .any(|s| kept(s) && nd.ann.lin[s] == Some(false) && !moves.contains(&s))
        });
        if hit {
            let sig = &mut m.prog.blocks[hb].sig;
            if stops {
                sig.stops.clear();
            } else {
                sig.kept.clear();
            }
            return true;
        }
    }
    false
}

/// A near block loses its flag `near`: a `once` perform through its own
/// capability with a live value with no `on abort` then needs the abort
/// rule.
fn clear_a_near_flag(m: &mut EffMirror) -> bool {
    let hit = m.prog.blocks.iter().position(|blk| {
        let own = blk.sig.caps.len().wrapping_sub(1);
        blk.sig.near
            && blk.nodes.iter().any(|nd| {
                matches!(nd.instr, EffInstr::Perform { cap, .. } if cap == own)
                    && nd.ann.lin.contains(&Some(false))
            })
    });
    let Some(b) = hit else {
        return false;
    };
    m.prog.blocks[b].sig.near = false;
    true
}

/// A wrong local copy: a call in a handled body whose own capability has
/// a `multi` operation (the effect `EFF_MIXED` of the glue) passes up that
/// capability while the frame holds a linear value. A copy of the frame
/// then copies the value: the multi rule must reject it.
fn add_a_local_copy(m: &mut EffMirror) -> bool {
    for &b in &m.handled.clone() {
        let caps = m.prog.blocks[b].sig.caps.clone();
        let Some(own) = caps.len().checked_sub(1) else {
            continue;
        };
        if caps[own] != EFF_MIXED {
            continue;
        }
        for n in 0..m.prog.blocks[b].nodes.len() {
            let nd = &m.prog.blocks[b].nodes[n];
            let Some(EffInstr::Call { block, caps, moves }) = call_of(&nd.instr) else {
                continue;
            };
            let kept =
                (0..nd.ann.lin.len()).any(|s| nd.ann.lin[s].is_some() && !moves.contains(&s));
            if !kept || caps.contains(&own) {
                continue;
            }
            let callee = &m.prog.blocks[block].sig;
            let (mut ccaps, clins) = (callee.caps.clone(), callee.lins.clone());
            ccaps.push(EFF_MIXED);
            let stub = add_stub(&mut m.prog, &ccaps, &clins);
            let mut caps = caps;
            caps.push(own);
            m.prog.blocks[b].nodes[n].instr = EffInstr::Call {
                block: stub,
                caps,
                moves,
            };
            return true;
        }
    }
    false
}

/// The handler of a stop capability gets a clause that resumes: the
/// clause is not inert.
fn resume_in_a_stop_clause(m: &mut EffMirror) -> bool {
    let at = m.prog.blocks.iter().enumerate().find_map(|(b, blk)| {
        blk.nodes.iter().enumerate().find_map(|(n, nd)| {
            let EffInstr::Handle { body, clauses, .. } = &nd.instr else {
                return None;
            };
            let bs = &m.prog.blocks.get(*body)?.sig;
            let own = bs.caps.len().checked_sub(1)?;
            (bs.stops.get(own) == Some(&true) && !clauses.is_empty()).then_some((b, n, clauses[0]))
        })
    });
    let Some((b, n, c)) = at else {
        return false;
    };
    let cs = &m.prog.blocks[c].sig;
    let ann = |k: bool| EffAnn {
        env: cs.caps.clone(),
        lin: Vec::new(),
        k,
    };
    let resumes = EffBlock {
        sig: EffSig {
            caps: cs.caps.clone(),
            rets: Vec::new(),
            kmode: cs.kmode,
            lins: Vec::new(),
            rups: None,
            kept: Vec::new(),
            stops: Vec::new(),
            near: false,
        },
        nslots: 0,
        nodes: vec![
            EffNode {
                instr: EffInstr::Resume,
                succ: vec![1],
                ann: ann(true),
            },
            EffNode {
                instr: EffInstr::Return,
                succ: Vec::new(),
                ann: ann(false),
            },
        ],
    };
    m.prog.blocks.push(resumes);
    let new = m.prog.blocks.len() - 1;
    if let EffInstr::Handle { clauses, .. } = &mut m.prog.blocks[b].nodes[n].instr {
        clauses[0] = new;
    }
    true
}

/// The change of [`drop_an_on_abort`] in block `b`, at a call that passes
/// up a capability `c` with `aborts(c)`. The linear parameters of the
/// block keep their flags.
fn drop_on_abort_in(m: &mut EffMirror, b: usize, aborts: &dyn Fn(usize) -> bool) -> bool {
    let params = m.prog.blocks[b].sig.lins.len();
    let slot = m.prog.blocks[b].nodes.iter().find_map(|nd| {
        let EffInstr::Call { caps, moves, .. } = &nd.instr else {
            return None;
        };
        let at_abort = caps.iter().any(|&c| aborts(c));
        let s = (params..nd.ann.lin.len())
            .find(|&s| nd.ann.lin[s] == Some(true) && !moves.contains(&s))?;
        at_abort.then_some(s)
    });
    let Some(s) = slot else {
        return false;
    };
    set_off(m, b, s);
    true
}

/// Slot `s` of block `b` gets no `on abort` handler: in each acquire, each
/// annotation and each callee that takes it.
fn set_off(m: &mut EffMirror, b: usize, s: usize) {
    for n in 0..m.prog.blocks[b].nodes.len() {
        let node = &mut m.prog.blocks[b].nodes[n];
        if let Some(x) = node.ann.lin.get_mut(s) {
            if x.is_some() {
                *x = Some(false);
            }
        }
        let acquires = matches!(node.instr, EffInstr::Acquire { slot, .. } if slot == s);
        match call_of(&node.instr) {
            _ if acquires => {
                node.instr = EffInstr::Acquire {
                    slot: s,
                    on_abort: false,
                };
            }
            Some(EffInstr::Call { block, caps, moves }) if moves.contains(&s) => {
                let callee = &m.prog.blocks[block].sig;
                let callee = (callee.caps.clone(), callee.lins.clone());
                let lins: Vec<bool> = moves
                    .iter()
                    .zip(&callee.1)
                    .map(|(&mv, &oa)| oa && mv != s)
                    .collect();
                let stub = add_stub(&mut m.prog, &callee.0, &lins);
                m.prog.blocks[b].nodes[n].instr = EffInstr::Call {
                    block: stub,
                    caps,
                    moves,
                };
            }
            _ => {}
        }
    }
}

/// A missed copy: a call of the body where a linear value stays live
/// passes up the `multi` effect (a wrong `multi_at`).
fn add_a_copy(m: &mut EffMirror) -> bool {
    let b = m.block;
    let env = m.prog.blocks[b].sig.caps.clone();
    let Some(mc) = env.iter().position(|&e| e == EFF_MULTI) else {
        return false;
    };
    for n in 0..m.prog.blocks[b].nodes.len() {
        let nd = &m.prog.blocks[b].nodes[n];
        let Some(EffInstr::Call { block, caps, moves }) = call_of(&nd.instr) else {
            continue;
        };
        let kept = (0..nd.ann.lin.len()).any(|s| nd.ann.lin[s].is_some() && !moves.contains(&s));
        if !kept || caps.contains(&mc) {
            continue;
        }
        let callee = &m.prog.blocks[block].sig;
        let callee = (callee.caps.clone(), callee.lins.clone());
        let mut ccaps = callee.0.clone();
        ccaps.push(EFF_MULTI);
        let stub = add_stub(&mut m.prog, &ccaps, &callee.1);
        let mut caps = caps;
        caps.push(mc);
        m.prog.blocks[b].nodes[n].instr = EffInstr::Call {
            block: stub,
            caps,
            moves,
        };
        return true;
    }
    false
}

/// A missed cancel of a task: a call of the body that moves a linear value
/// with no `on abort` becomes a start of a task that the scope can cancel
/// (a wrong `spawned_at`, or a glue that forgets the task rule of W0602).
/// The callee aborts (the `once` operation of `A`) while it holds the
/// values, as the stub of the glue for such a start does.
fn add_a_cancel(m: &mut EffMirror) -> bool {
    let b = m.block;
    let env = m.prog.blocks[b].sig.caps.clone();
    let Some(ac) = env.iter().position(|&e| e == EFF_ONCE) else {
        return false;
    };
    for n in 0..m.prog.blocks[b].nodes.len() {
        let nd = &m.prog.blocks[b].nodes[n];
        let Some(EffInstr::Call { block, caps, moves }) = call_of(&nd.instr) else {
            continue;
        };
        if !moves
            .iter()
            .any(|&s| nd.ann.lin.get(s) == Some(&Some(false)))
        {
            continue;
        }
        let callee = &m.prog.blocks[block].sig;
        let (mut ccaps, lins) = (callee.caps.clone(), callee.lins.clone());
        let mut caps = caps;
        if !ccaps.contains(&EFF_ONCE) {
            ccaps.push(EFF_ONCE);
            caps.push(ac);
        }
        let stub = add_stub(&mut m.prog, &ccaps, &lins);
        // The stub aborts first: a `perform` of `A` before its consumes.
        let cap = ccaps.iter().position(|&e| e == EFF_ONCE).unwrap_or(0);
        let sb = &mut m.prog.blocks[stub];
        for node in &mut sb.nodes {
            for x in &mut node.succ {
                *x += 1;
            }
        }
        let ann = EffAnn {
            env: ccaps.clone(),
            lin: lins.iter().map(|&oa| Some(oa)).collect(),
            k: false,
        };
        sb.nodes.insert(
            0,
            EffNode {
                instr: EffInstr::Perform { cap, op: 0 },
                succ: vec![1],
                ann,
            },
        );
        m.prog.blocks[b].nodes[n].instr = EffInstr::Call {
            block: stub,
            caps,
            moves,
        };
        return true;
    }
    false
}

/// A resume in a clause of `fail` (a type pass that misses W0504): the
/// first node of a clause body of `fail` becomes a `resume`, with `k` (the
/// state at the entry of a clause). Only the rule of W0504 breaks.
fn add_a_resume_of_fail(m: &mut EffMirror) -> bool {
    let b = body(m);
    if b.sig.kmode != Some(OpMode::Fail) {
        return false;
    }
    let Some(first) = b.nodes.first_mut() else {
        return false;
    };
    if matches!(first.instr, EffInstr::Return)
        || matches!(&first.instr, EffInstr::Call { moves, .. } if !moves.is_empty())
        || first.ann.lin.iter().any(Option::is_some)
    {
        return false;
    }
    first.instr = EffInstr::Resume;
    first.ann.k = true;
    true
}

/// A call of block `b` that does nothing: a callee with no capability and
/// no linear parameter.
fn nop_call(p: &mut EffProg) -> EffInstr {
    let stub = add_stub(p, &[], &[]);
    EffInstr::Call {
        block: stub,
        caps: Vec::new(),
        moves: Vec::new(),
    }
}

/// A lost linear value: the glue forgets a linear value of the body in the
/// whole body (each acquire, each consume, each call that takes it and each
/// annotation). The rules of the model still hold, but the mirror no longer
/// holds a value that the facts keep live (`live_linear`).
fn erase_a_linear_value(m: &mut EffMirror) -> bool {
    let b = m.block;
    let blk = &m.prog.blocks[b];
    if !blk.sig.lins.is_empty() {
        return false;
    }
    let Some(s) = (0..blk.nslots).find(|&s| {
        blk.nodes
            .iter()
            .any(|nd| nd.ann.lin.get(s).is_some_and(Option::is_some))
    }) else {
        return false;
    };
    if blk
        .nodes
        .iter()
        .any(|nd| matches!(&nd.instr, EffInstr::Handle { moves, .. } if moves.contains(&s)))
    {
        return false;
    }
    for n in 0..m.prog.blocks[b].nodes.len() {
        if let Some(x) = m.prog.blocks[b].nodes[n].ann.lin.get_mut(s) {
            *x = None;
        }
        let instr = &m.prog.blocks[b].nodes[n].instr;
        let touches = matches!(instr, EffInstr::Acquire { slot, .. } | EffInstr::Consume { slot } if *slot == s);
        if touches {
            let call = nop_call(&mut m.prog);
            m.prog.blocks[b].nodes[n].instr = call;
            continue;
        }
        let Some(EffInstr::Call { block, caps, moves }) = call_of(instr) else {
            continue;
        };
        let Some(at) = moves.iter().position(|&x| x == s) else {
            continue;
        };
        let callee = &m.prog.blocks[block].sig;
        let (ccaps, mut lins) = (callee.caps.clone(), callee.lins.clone());
        lins.remove(at);
        let mut moves = moves;
        moves.remove(at);
        let stub = add_stub(&mut m.prog, &ccaps, &lins);
        m.prog.blocks[b].nodes[n].instr = EffInstr::Call {
            block: stub,
            caps,
            moves,
        };
    }
    true
}

/// A lost `resume`: a `resume` of a clause body does nothing. The rules of
/// the model still hold (an edge can drop the continuation), but the
/// mirror no longer has the use of the continuation that the facts have.
fn drop_a_resume(m: &mut EffMirror) -> bool {
    let b = m.block;
    let Some(n) = m.prog.blocks[b]
        .nodes
        .iter()
        .position(|nd| matches!(nd.instr, EffInstr::Resume))
    else {
        return false;
    };
    let call = nop_call(&mut m.prog);
    m.prog.blocks[b].nodes[n].instr = call;
    true
}

/// A lost abort: a call of the body that can abort (its callee has the
/// effect `A`) while a linear value stays live loses the effect `A`. The
/// rules of the model still hold, but the mirror no longer has the abort
/// that the facts have (`may_abort`).
fn drop_an_abort(m: &mut EffMirror) -> bool {
    let b = m.block;
    for n in 0..m.prog.blocks[b].nodes.len() {
        let nd = &m.prog.blocks[b].nodes[n];
        let Some(EffInstr::Call { block, caps, moves }) = call_of(&nd.instr) else {
            continue;
        };
        // A token has `on abort` and needs no abort point: only a linear
        // value counts.
        let kept = (0..nd.ann.lin.len())
            .any(|s| nd.ann.lin[s].is_some() && !moves.contains(&s) && !m.tokens.contains(&s));
        let callee = &m.prog.blocks[block].sig;
        let Some(at) = callee.caps.iter().position(|&e| e == EFF_ONCE) else {
            continue;
        };
        if !kept || m.prog.blocks[block].nodes.len() != callee.lins.len() + 1 {
            continue;
        }
        let (mut ccaps, lins) = (callee.caps.clone(), callee.lins.clone());
        ccaps.remove(at);
        let mut caps = caps;
        caps.remove(at);
        let stub = add_stub(&mut m.prog, &ccaps, &lins);
        m.prog.blocks[b].nodes[n].instr = EffInstr::Call {
            block: stub,
            caps,
            moves,
        };
        return true;
    }
    false
}

/// A wrong `on abort`: a linear value of the body with an `on abort`
/// handler gets none, in the whole body. Where no abort sees it, the rules
/// of the model still hold, but the mirror has another flag than the type
/// of the value (`has_on_abort`).
fn flip_an_on_abort(m: &mut EffMirror) -> bool {
    let b = m.block;
    let params = m.prog.blocks[b].sig.lins.len();
    let Some(s) = (params..m.prog.blocks[b].nslots).find(|&s| {
        m.prog.blocks[b]
            .nodes
            .iter()
            .any(|nd| nd.ann.lin.get(s) == Some(&Some(true)))
    }) else {
        return false;
    };
    set_off(m, b, s);
    true
}

/// A lost token: the glue forgets the token of an affine value or of a
/// `once` value in the whole body (each acquire, each consume and each
/// annotation). The rules of the model still hold, but the mirror no longer
/// has the state of the value (`spec_tok`).
fn erase_a_token(m: &mut EffMirror) -> bool {
    let b = m.block;
    let Some(s) = m.tokens.iter().copied().find(|&s| {
        m.prog.blocks[b]
            .nodes
            .iter()
            .any(|nd| nd.ann.lin.get(s).is_some_and(Option::is_some))
    }) else {
        return false;
    };
    for n in 0..m.prog.blocks[b].nodes.len() {
        if let Some(x) = m.prog.blocks[b].nodes[n].ann.lin.get_mut(s) {
            *x = None;
        }
        let instr = &m.prog.blocks[b].nodes[n].instr;
        if matches!(instr, EffInstr::Acquire { slot, .. } | EffInstr::Consume { slot } if *slot == s)
        {
            let call = nop_call(&mut m.prog);
            m.prog.blocks[b].nodes[n].instr = call;
        }
    }
    true
}

/// A lost use: a use that keeps an affine value or a `once` value (a
/// `Consume` of its token, then an `Acquire`) does nothing. The rules of
/// the model still hold, but the mirror no longer has the use that the
/// facts have (`uses`).
fn drop_a_token_use(m: &mut EffMirror) -> bool {
    let b = m.block;
    let nodes = &m.prog.blocks[b].nodes;
    let Some((n, s)) = (0..nodes.len().saturating_sub(1)).find_map(|n| {
        match (&nodes[n].instr, &nodes[n + 1].instr) {
            (EffInstr::Consume { slot }, EffInstr::Acquire { slot: t, .. })
                if slot == t && m.tokens.contains(slot) && nodes[n].succ == vec![n + 1] =>
            {
                Some((n, *slot))
            }
            _ => None,
        }
    }) else {
        return false;
    };
    let (c1, c2) = (nop_call(&mut m.prog), nop_call(&mut m.prog));
    let blk = &mut m.prog.blocks[b];
    blk.nodes[n].instr = c1;
    blk.nodes[n + 1].instr = c2;
    blk.nodes[n + 1].ann.lin[s] = Some(true);
    true
}

/// A lost use of a linear value: a use that keeps a linear value of the
/// body (a `Consume` of its slot, then an `Acquire`) does nothing. The
/// rules of the model still hold, but the mirror no longer has the use
/// that the facts have (`spec_lin_use_ok`).
fn drop_a_linear_use(m: &mut EffMirror) -> bool {
    let b = m.block;
    let Some((_, slots)) = m.frames.first() else {
        return false;
    };
    let linear: BTreeSet<usize> = slots
        .values()
        .copied()
        .filter(|s| !m.tokens.contains(s))
        .collect();
    let nodes = &m.prog.blocks[b].nodes;
    let Some((n, s, oa)) = (0..nodes.len().saturating_sub(1)).find_map(|n| {
        match (&nodes[n].instr, &nodes[n + 1].instr) {
            (EffInstr::Consume { slot }, EffInstr::Acquire { slot: t, on_abort })
                if slot == t && linear.contains(slot) && nodes[n].succ == vec![n + 1] =>
            {
                Some((n, *slot, *on_abort))
            }
            _ => None,
        }
    }) else {
        return false;
    };
    let (c1, c2) = (nop_call(&mut m.prog), nop_call(&mut m.prog));
    let blk = &mut m.prog.blocks[b];
    blk.nodes[n].instr = c1;
    blk.nodes[n + 1].instr = c2;
    blk.nodes[n + 1].ann.lin[s] = Some(oa);
    true
}

/// The mutations of the translation validation: each one keeps the rules
/// of the model in many mirrors, and loses a fact of the checker.
const LOSSES: [(&str, Mutation); 7] = [
    ("erase a linear value", erase_a_linear_value),
    ("drop a resume", drop_a_resume),
    ("drop an abort", drop_an_abort),
    ("flip an on abort", flip_an_on_abort),
    ("erase a token", erase_a_token),
    ("drop a token use", drop_a_token_use),
    ("drop a linear use", drop_a_linear_use),
];

/// The mutations, by name.
type Mutation = fn(&mut EffMirror) -> bool;
const MUTATIONS: [(&str, Mutation); 13] = [
    ("drop a consume", drop_a_consume),
    ("add a false resume", add_a_false_resume),
    ("forget a live value", forget_a_live_value),
    ("drop an on abort", drop_an_on_abort),
    ("add a copy", add_a_copy),
    ("add a cancel", add_a_cancel),
    (
        "drop an on abort in a handled body",
        drop_an_on_abort_in_a_handled_body,
    ),
    ("add a resume in a clause of fail", add_a_resume_of_fail),
    ("drop a kept slot", drop_a_kept_slot),
    ("drop a stop capability", drop_a_stop_capability),
    ("resume in a stop clause", resume_in_a_stop_clause),
    ("clear a near flag", clear_a_near_flag),
    ("add a local copy", add_a_local_copy),
];

/// The corpus programs in scope of the `ir` pipeline.
fn corpus() -> Vec<(String, String)> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut paths: Vec<_> = fs::read_dir(root.join("tests/programs"))
        .expect("tests/programs exists")
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|x| x == "wf"))
        .collect();
    paths.sort();
    paths
        .into_iter()
        .filter(|p| std::env::var("EFF_FILE").map_or(true, |f| p.ends_with(&f)))
        .map(|p| {
            let name = p
                .file_name()
                .map_or_else(String::new, |n| n.to_string_lossy().into_owned());
            (
                name,
                fs::read_to_string(&p).expect("the program is readable"),
            )
        })
        .collect()
}

/// The bodies that both accept and whose mirror has a handled body whose
/// clause can stop an abort.
static HANDLED: AtomicUsize = AtomicUsize::new(0);
/// The bodies of [`HANDLED`] whose mirror moves a linear value into a
/// handled body.
static MOVED_IN: AtomicUsize = AtomicUsize::new(0);
/// The pairs `live_linear(v, n)` at the nodes of the bodies that both
/// accept, where the mirror holds `v` in a slot of the frame of `n`.
static HELD: AtomicUsize = AtomicUsize::new(0);
/// The pairs `live_linear(v, n)` at the nodes of the bodies that both
/// accept, where the frame of `n` has no slot for `v` (or an abort path
/// makes `v` live into `n`): the translation validation checks the
/// premises of the rules on the facts there.
static DIRECT: AtomicUsize = AtomicUsize::new(0);

/// Counts the pairs `live_linear(v, n)` of [`HELD`] and [`DIRECT`] for the
/// mirror `m` of a body with the fact nodes `nodes`.
fn count_live(f: &weft_facts::FnFacts, nodes: &[NodeId], m: &EffMirror) {
    let n = f.nodes.len();
    let mut succ = vec![Vec::new(); n];
    for &(a, b) in &f.cfg_edge {
        succ[a.index()].push(b.index());
    }
    let has = |r: &[(weft_facts::VarId, NodeId)], v: usize, p: usize| {
        r.iter().any(|&(x, q)| x.index() == v && q.index() == p)
    };
    for v in (0..f.vars.len()).filter(|&v| f.vars[v].flags.linear) {
        let gen: Vec<bool> = (0..n)
            .map(|p| {
                (has(&f.rebound_at, v, p) && !has(&f.empty_at, v, p)) || has(&f.overwrites, v, p)
            })
            .collect();
        let kill: Vec<bool> = (0..n)
            .map(|p| {
                (has(&f.moved_at, v, p) && !has(&f.rest_linear, v, p)) || has(&f.unwound_at, v, p)
            })
            .collect();
        let live = weft_verified::dataflow::propagate(&succ, &gen, &kill);
        for (i, p) in nodes.iter().enumerate() {
            if !live[p.index()] {
                continue;
            }
            let c = &m.chains[i];
            let slotted = m.frames[c.frame].1.contains_key(&v) && !c.pre.contains(&v);
            let at = if slotted { &HELD } else { &DIRECT };
            at.fetch_add(1, Ordering::Relaxed);
        }
    }
}

/// The uses of an affine value or of a `once` value (not linear, not a
/// continuation; a variable with a `moved_at` fact, or a `once` value) at
/// the nodes of the bodies that both accept, where the mirror has a token
/// of the value in the frame of the node: the model decides W0302, W0502
/// and W0503 for them.
static TOK_HELD: AtomicUsize = AtomicUsize::new(0);
/// The uses of [`TOK_HELD`] where the mirror has no token: the certificate
/// checks them on the facts only (`eff_moves_rest`).
static TOK_DIRECT: AtomicUsize = AtomicUsize::new(0);

/// Counts the uses of [`TOK_HELD`] and [`TOK_DIRECT`] for the mirror `m`
/// of a body with the fact nodes `nodes`.
fn count_tokens(f: &weft_facts::FnFacts, nodes: &[NodeId], m: &EffMirror) {
    let moved: BTreeSet<usize> = f.moved_at.iter().map(|(v, _)| v.index()).collect();
    for &(v, p) in &f.uses {
        let v = v.index();
        let info = &f.vars[v];
        if info.flags.linear
            || info.kind == weft_facts::VarKind::Continuation
            || !(moved.contains(&v) || info.flags.once || info.flags.immovable)
        {
            continue;
        }
        let Some(i) = nodes.iter().position(|&n| n == p) else {
            continue;
        };
        let c = &m.chains[i];
        let held = c.frame == 0
            && m.frames[c.frame]
                .1
                .get(&v)
                .is_some_and(|s| m.tokens.contains(s));
        let at = if held { &TOK_HELD } else { &TOK_DIRECT };
        at.fetch_add(1, Ordering::Relaxed);
    }
}

/// The uses of a linear value at the nodes of the bodies that both accept,
/// where the frame of the node has a slot for the value and no abort path
/// makes it live into the node: the model decides W0302 and W0502 for them
/// (`spec_lin_use_ok`).
static LIN_HELD: AtomicUsize = AtomicUsize::new(0);
/// The uses of [`LIN_HELD`] where the frame has no slot for the value: the
/// certificate checks them on the facts only (`eff_moves_rest`).
static LIN_DIRECT: AtomicUsize = AtomicUsize::new(0);

/// Counts the uses of [`LIN_HELD`] and [`LIN_DIRECT`] for the mirror `m`
/// of a body with the fact nodes `nodes`.
fn count_linear_uses(f: &weft_facts::FnFacts, nodes: &[NodeId], m: &EffMirror) {
    for &(v, p) in &f.uses {
        let v = v.index();
        let info = &f.vars[v];
        if !info.flags.linear || info.kind == weft_facts::VarKind::Continuation {
            continue;
        }
        let Some(i) = nodes.iter().position(|&n| n == p) else {
            continue;
        };
        let c = &m.chains[i];
        let slotted = m.frames[c.frame].1.contains_key(&v) && !c.pre.contains(&v);
        let at = if slotted { &LIN_HELD } else { &LIN_DIRECT };
        at.fetch_add(1, Ordering::Relaxed);
    }
}

/// A `handle` of the mirror moves a linear value into its body.
fn moves_into_a_handle(m: &EffMirror) -> bool {
    m.prog.blocks.iter().any(|b| {
        b.nodes
            .iter()
            .any(|n| matches!(&n.instr, EffInstr::Handle { moves, .. } if !moves.is_empty()))
    })
}

/// The verdict of the effects check on one body.
#[derive(Debug, PartialEq, Eq)]
enum Verdict {
    /// Out of the fragment, with the reason.
    Out(&'static str),
    /// The checker and the check accept it.
    Accepted,
    /// The checker and the check reject it.
    Rejected,
    /// The checker rejects it, the mirror passes the check and the
    /// validation, and the direct check of W0302, W0502 and W0503 on the
    /// facts (`eff_moves_rest`) rejects it.
    OnFacts,
    /// The checker rejects it and the check accepts it (the check does not
    /// see the reason of the checker: a gap, not an error).
    CheckerOnly,
    /// The checker accepts it and the check rejects it: an error.
    Disagreement(String),
}

/// The verdicts of each body of each component of a program, by the name
/// of the function of the component. With `mutate`, also the mutations on
/// each body that the check accepts: (made, caught) for each mutation.
fn verdicts(
    name: &str,
    src: &str,
    mut mutate: Option<&mut [(usize, usize); 20]>,
) -> Vec<(String, Verdict)> {
    let c = check_source(name, src, Options::from_markers(src));
    if !c
        .analysis
        .ir_scope
        .as_ref()
        .is_some_and(weft_sema::Scope::in_scope)
    {
        return Vec::new();
    }
    let built = weft_sema::irbuild::build(&c.analysis);
    let (prog, comps) = weft_sema::factgen::full_components(&c.analysis, built);
    let Ok(comps) = comps else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for comp in &comps {
        let fname = comp.facts.name.clone();
        let bad = effect_violations(&comp.facts);
        let flows = weft_check::proof::flow_facts(&comp.facts).expect("the rows are in range");
        let ms = match eff_mirrors(&prog.program, &prog.tys, comp) {
            Err(why) => {
                if std::env::var("EFF_DUMP").is_ok() {
                    eprintln!(
                        "{name} `{fname}`: {why}; clauses {:?} closures {:?} handled {:?}",
                        comp.emitted.clause_entries,
                        comp.emitted.closure_entries,
                        comp.emitted.handled_entries
                    );
                    eprintln!("{}", weft_check::bridge::facts_text(&comp.facts));
                }
                out.push((fname, Verdict::Out(why)));
                continue;
            }
            Ok(ms) => ms,
        };
        // The nodes in no body must have no effects error (`eff_rest`).
        assert!(
            flow_wf(&flows),
            "{name} `{fname}`: the facts mirror is not well formed"
        );
        let mut cover = vec![false; comp.facts.nodes.len()];
        for p in ms.iter().flat_map(|m| &m.nodes) {
            cover[p.index()] = true;
        }
        let mm = moves_multi(&flows);
        let rest = eff_rest(&flows, &mm, &cover);
        for (k, one) in ms.into_iter().enumerate() {
            let m = match one.mirror {
                Err(why) => {
                    if std::env::var("EFF_WHY").is_ok_and(|w| w == why)
                        && std::env::var("EFF_DUMP").is_ok()
                    {
                        eprintln!(
                            "{name} `{fname}` body {k}: {why}; nodes {:?}; clauses {:?} closures {:?}",
                            one.nodes, comp.emitted.clause_entries, comp.emitted.closure_entries
                        );
                        eprintln!("{}", weft_check::bridge::facts_text(&comp.facts));
                    }
                    out.push((fname.clone(), Verdict::Out(why)));
                    continue;
                }
                Ok(m) => m,
            };
            // W0504 is an error of the type pass: a clause of `fail` that
            // resumes.
            let fail = m.prog.blocks[m.block].sig.kmode == Some(OpMode::Fail)
                && w0504_rejects(&prog.program, one.body, &c.diags);
            let rejected = fail || one.nodes.iter().any(|p| bad.contains(p));
            let res = eff_check(&m.prog);
            if mutate.is_some() && !rejected && res.is_ok() && !m.handled.is_empty() {
                HANDLED.fetch_add(1, Ordering::Relaxed);
                if moves_into_a_handle(&m) {
                    MOVED_IN.fetch_add(1, Ordering::Relaxed);
                }
            }
            let held = || {
                eff_refinement(&comp.facts, &one.nodes, &m)
                    .is_some_and(|map| eff_refines(&flows, &mm, &m.prog, &map))
            };
            // The direct check of W0302, W0502 and W0503 on the facts.
            let moves = || {
                eff_refinement(&comp.facts, &one.nodes, &m)
                    .is_some_and(|map| eff_moves_rest(&flows, &mm, &map))
            };
            let v = match (rejected, res) {
                (_, Ok(())) if !held() => {
                    if std::env::var("EFF_DUMP").is_ok_and(|d| d == "refine") {
                        eprintln!("{name} `{fname}` body {k}: {:#?}", m.prog);
                        eprintln!(
                            "first: {:?}, chains: {:?}, frames: {:?}, nodes: {:?}",
                            m.first, m.chains, m.frames, one.nodes
                        );
                        eprintln!("{}", weft_check::bridge::facts_text(&comp.facts));
                    }
                    Verdict::Out(EFF_REFINE_FAILS)
                }
                (_, Ok(())) if !rest => {
                    if std::env::var("EFF_DUMP").is_ok_and(|d| d == "rest") {
                        eprintln!("{name} `{fname}` body {k}: an error at a node in no body");
                        for (i, x) in cover.iter().enumerate() {
                            let n = NodeId(u32::try_from(i).unwrap_or(u32::MAX));
                            if !x && bad.contains(&n) {
                                let info = &comp.facts.nodes[i];
                                eprintln!(
                                    "  at {i}: {} / {} / {} / {}",
                                    info.kind, info.at, info.label, info.detail
                                );
                            }
                        }
                    }
                    Verdict::Out(EFF_REST_FAILS)
                }
                (false, Ok(())) if !moves() => {
                    Verdict::Disagreement(format!("body {k}: {EFF_MOVES_FAILS}"))
                }
                (true, Ok(())) if !moves() => Verdict::OnFacts,
                (false, Ok(())) => Verdict::Accepted,
                (true, Err(_)) => Verdict::Rejected,
                (true, Ok(())) => {
                    if std::env::var("EFF_DUMP").is_ok_and(|d| d == "checker") {
                        eprintln!("{name} `{fname}` body {k}: {:#?}", m.prog);
                        eprintln!("first: {:?}, nodes: {:?}", m.first, one.nodes);
                        eprintln!("{}", weft_check::bridge::facts_text(&comp.facts));
                    }
                    Verdict::CheckerOnly
                }
                (false, Err(e)) => {
                    if std::env::var("EFF_DUMP").is_ok() {
                        eprintln!("{name} `{fname}` body {k}: {:#?}", m.prog);
                        eprintln!("first: {:?}, nodes: {:?}", m.first, one.nodes);
                        eprintln!("{}", weft_check::bridge::facts_text(&comp.facts));
                    }
                    Verdict::Disagreement(format!("body {k}: {e:?}"))
                }
            };
            if v == Verdict::Accepted {
                if let Some(counts) = mutate.as_deref_mut() {
                    count_live(&comp.facts, &one.nodes, &m);
                    count_tokens(&comp.facts, &one.nodes, &m);
                    count_linear_uses(&comp.facts, &one.nodes, &m);
                    for (i, (_, mutation)) in MUTATIONS.iter().enumerate() {
                        let mut again = eff_mirrors(&prog.program, &prog.tys, comp)
                            .expect("the mirrors are the same")
                            .swap_remove(k)
                            .mirror
                            .expect("the mirror is the same");
                        if mutation(&mut again) {
                            counts[i].0 += 1;
                            counts[i].1 += usize::from(eff_check(&again.prog).is_err());
                        }
                    }
                    // The losses: where the rules of the model still hold,
                    // the translation validation must find the lost fact.
                    for (i, (_, loss)) in LOSSES.iter().enumerate() {
                        let mut again = eff_mirrors(&prog.program, &prog.tys, comp)
                            .expect("the mirrors are the same")
                            .swap_remove(k)
                            .mirror
                            .expect("the mirror is the same");
                        if loss(&mut again) && eff_check(&again.prog).is_ok() {
                            let held = eff_refinement(&comp.facts, &one.nodes, &again)
                                .is_some_and(|map| eff_refines(&flows, &mm, &again.prog, &map));
                            if held && std::env::var("EFF_DUMP").is_ok_and(|d| d == "loss") {
                                eprintln!("{name} `{fname}` body {k}: loss {i} not found");
                            }
                            counts[MUTATIONS.len() + i].0 += 1;
                            counts[MUTATIONS.len() + i].1 += usize::from(!held);
                        }
                    }
                }
            }
            out.push((fname.clone(), v));
        }
    }
    out
}

#[test]
fn each_corpus_body_in_the_fragment_passes_the_effects_check() {
    let mut reasons: BTreeMap<&'static str, usize> = BTreeMap::new();
    let (mut all, mut accepted, mut rejected, mut checker_only) = (0usize, 0usize, 0usize, 0usize);
    let mut on_facts = 0usize;
    let mut disagreements = Vec::new();
    let mut gaps = Vec::new();
    let mut facts_only = Vec::new();
    let mut counts = [(0usize, 0usize); 20];
    for (name, src) in corpus() {
        for (fname, v) in verdicts(&name, &src, Some(&mut counts)) {
            all += 1;
            match v {
                Verdict::Out(why) => {
                    if std::env::var("EFF_WHY").is_ok_and(|w| w == why) {
                        eprintln!("why: {name} `{fname}`");
                    }
                    *reasons.entry(why).or_default() += 1;
                }
                Verdict::Accepted => accepted += 1,
                Verdict::Rejected => rejected += 1,
                Verdict::OnFacts => {
                    on_facts += 1;
                    facts_only.push(format!("{name}: `{fname}`"));
                }
                Verdict::CheckerOnly => {
                    checker_only += 1;
                    gaps.push(format!("{name}: `{fname}`"));
                }
                Verdict::Disagreement(e) => disagreements.push(format!("{name}: `{fname}` {e}")),
            }
        }
    }
    let inside = accepted + rejected + on_facts + checker_only + disagreements.len();
    eprintln!(
        "{inside} of {all} bodies in the fragment: {accepted} accepted by both, {rejected} \
         rejected by both, {on_facts} rejected by the checker and by the check on the facts \
         (W0302, W0502, W0503), {checker_only} rejected by the checker only, {} disagreements",
        disagreements.len()
    );
    let mut top: Vec<_> = reasons.iter().collect();
    top.sort_by(|a, b| b.1.cmp(a.1));
    for (why, n) in top {
        eprintln!("  out: {n:4} {why}");
    }
    for g in &gaps {
        eprintln!("  checker only: {g}");
    }
    for g in &facts_only {
        eprintln!("  on the facts only: {g}");
    }
    let (handled, moved_in) = (
        HANDLED.load(Ordering::Relaxed),
        MOVED_IN.load(Ordering::Relaxed),
    );
    eprintln!(
        "  accepted with a handled body whose clause can stop an abort: {handled} \
         ({moved_in} move a linear value into it)"
    );
    for ((what, _), (made, caught)) in MUTATIONS.iter().zip(&counts) {
        eprintln!("  mutation `{what}`: {caught} of {made} caught");
    }
    eprintln!(
        "  live linear values at the nodes of the accepted bodies: {} in a slot of the mirror, {} \
         checked on the facts",
        HELD.load(Ordering::Relaxed),
        DIRECT.load(Ordering::Relaxed)
    );
    eprintln!(
        "  uses of affine and once values at the nodes of the accepted bodies: {} with a token \
         of the mirror, {} checked on the facts only",
        TOK_HELD.load(Ordering::Relaxed),
        TOK_DIRECT.load(Ordering::Relaxed)
    );
    eprintln!(
        "  uses of linear values at the nodes of the accepted bodies: {} with a slot of the \
         mirror, {} checked on the facts only",
        LIN_HELD.load(Ordering::Relaxed),
        LIN_DIRECT.load(Ordering::Relaxed)
    );
    for ((what, _), (made, caught)) in LOSSES.iter().zip(&counts[MUTATIONS.len()..]) {
        eprintln!("  loss `{what}`: {caught} of {made} found by the translation validation");
    }
    assert!(
        disagreements.is_empty(),
        "the effects check rejects bodies that the checker accepts:\n{}",
        disagreements.join("\n")
    );
    // Each error of the checker at a node of a body in the fragment is in
    // the certificate: the mirror finds it, or `eff_moves_rest` does.
    assert!(
        gaps.is_empty(),
        "the checker rejects bodies that the effects certificate accepts:\n{}",
        gaps.join("\n")
    );
    for ((what, _), (made, caught)) in MUTATIONS.iter().zip(&counts) {
        assert_eq!(made, caught, "the check misses the mutation `{what}`");
    }
    for ((what, _), (made, caught)) in LOSSES.iter().zip(&counts[MUTATIONS.len()..]) {
        assert_eq!(
            made, caught,
            "the translation validation misses the loss `{what}`"
        );
    }
    if std::env::var("EFF_FILE").is_err() {
        // The ratchet: raise these numbers when the coverage grows.
        // The W0504 mode (a clause of `fail` has no continuation) moved the
        // four clauses of `fail` that resume (program 121) from "accepted" to
        // "rejected by both". Plan stage DEADCAP (a perform through a
        // capability whose handler ended stops the run) brought in the
        // bodies with a run outside the handler of a capture. The check of
        // `live_across_multi` at the nodes in no body (`eff_rest`) moved one
        // body (`resource_temporary` of program 125, W0503) from "accepted"
        // to "out": its error is at a node in no body. A read of a linear
        // value in another body (a closure body or a clause body) brought
        // in 4 more. The floors were stale; the end of a value with no move
        // at a node of the normal path, an overwrite in another body, a value
        // of a frame around that a handled body only binds, an edge that
        // acquires a value that is live at the join on another path, and the
        // new cases of program 273 bring them to these counts.
        assert!(
            inside >= 5591,
            "the coverage fell: {inside} bodies in the fragment"
        );
        assert!(
            accepted >= 5376,
            "the coverage fell: {accepted} bodies accepted"
        );
        assert!(
            rejected >= 215,
            "the coverage fell: {rejected} bodies rejected"
        );
        // The tokens (affine values and `once` values) moved 56 of the 61
        // bodies that only `eff_moves` rejected to "rejected by both": the
        // model sees their W0302, W0502 or W0503 error. The rule of the
        // linear uses and the copy rule with `spec_held` moved the other 5.
        // Three bodies are left (`landing_moves` of program 302 and `bad_move`
        // of program 450, W0302, and `once_before_abort` of program 455,
        // W0502): a clause or a callee that fails moves a value of the site
        // at a node of the handled body, and the root frame uses the value
        // later. A value with a fact at a node of a handled body has no
        // token (`tokens` in `eff_embed.rs`). The
        // checker rejects the body, so no proof is lost. This is a ceiling.
        assert!(
            on_facts <= 3,
            "bodies rejected by the check on the facts only: {on_facts}"
        );
        // Program 297 (`body_before`) gives the first local copy.
        let floors = [456, 5415, 999, 160, 37, 22, 1, 29, 0, 0, 0, 0, 1];
        for (((what, _), (made, _)), floor) in MUTATIONS.iter().zip(&counts).zip(floors) {
            assert!(*made >= floor, "fewer mutations `{what}`: {made}");
        }
        // The losses of the translation validation (`eff_refine`).
        let floors = [999, 652, 105, 786, 575, 212, 207];
        for (((what, _), (made, _)), floor) in
            LOSSES.iter().zip(&counts[MUTATIONS.len()..]).zip(floors)
        {
            assert!(*made >= floor, "fewer losses `{what}`: {made}");
        }
        assert!(
            HELD.load(Ordering::Relaxed) >= 2520,
            "fewer live linear values in a slot of the mirror"
        );
        assert!(
            TOK_HELD.load(Ordering::Relaxed) >= 1381,
            "fewer uses of affine and once values with a token of the mirror"
        );
        assert!(
            LIN_HELD.load(Ordering::Relaxed) >= 670,
            "fewer uses of linear values with a slot of the mirror"
        );
    }
}

/// Program 266: the probe (a dead `once` continuation when a `multi`
/// operation copies the clause) passes the check, and the twins (a live
/// continuation there: W0503) fail it.
#[test]
fn an_error_at_a_node_in_no_body_puts_the_body_outside() {
    // In program 81 the W0602 of `aborts` is at a `held` node of the
    // generic callee: the glue puts the node in no island, so no mirror
    // has it. The mirror of the body passes `eff_check` and `eff_refines`.
    // Only `eff_rest` finds the error, and the body is outside.
    let (name, src) = corpus()
        .into_iter()
        .find(|(n, _)| n == "81_generic_holds.wf")
        .expect("program 81 exists");
    let vs = verdicts(&name, &src, None);
    let of =
        |f: &str| -> Vec<&Verdict> { vs.iter().filter(|(n, _)| n == f).map(|(_, v)| v).collect() };
    for bad in ["aborts", "nested", "item_value_holds"] {
        let v = of(bad);
        assert!(
            !v.is_empty() && v.iter().all(|v| **v == Verdict::Out(EFF_REST_FAILS)),
            "`{bad}`: {v:?}"
        );
    }
    // The clean twins: no error, so the bodies are in.
    for ok in ["guarded", "no_abort_while_held"] {
        let v = of(ok);
        assert!(
            !v.is_empty() && v.iter().all(|v| **v == Verdict::Accepted),
            "`{ok}`: {v:?}"
        );
    }
}

#[test]
fn the_dead_once_copy_probe_passes_and_its_twins_fail() {
    let (name, src) = corpus()
        .into_iter()
        .find(|(n, _)| n == "266_dead_once_copy.wf")
        .expect("program 266 exists");
    let vs = verdicts(&name, &src, None);
    let of = |f: &str| -> Vec<&Verdict> {
        vs.iter()
            .filter(|(n, _)| n.starts_with(f))
            .map(|(_, v)| v)
            .collect()
    };
    for (f, v) in &vs {
        eprintln!("{f}: {v:?}");
    }
    // The clause of `Ask` (the dead continuation across `choose`) and the
    // clause of `Choice` are in. The entry bodies are in too: the clause
    // of `Ask` that does not resume stops the abort of the handled body,
    // and the mirror runs the handled body under a `handle` of its own.
    let inside = |v: &&&Verdict| !matches!(v, Verdict::Out(_));
    let probe = of("dead_copy");
    assert!(
        probe.iter().filter(inside).count() >= 2,
        "the probe: {probe:?}"
    );
    assert!(
        probe
            .iter()
            .filter(inside)
            .all(|v| **v == Verdict::Accepted),
        "the probe: {probe:?}"
    );
    for twin in ["live_copy", "half_copy"] {
        let vs = of(twin);
        assert!(
            vs.iter().any(|v| **v == Verdict::Rejected),
            "the twin `{twin}`: {vs:?}"
        );
        assert!(
            vs.iter()
                .filter(inside)
                .all(|v| matches!(v, Verdict::Accepted | Verdict::Rejected)),
            "the twin `{twin}`: {vs:?}"
        );
    }
}

/// Program 161: the bodies that start tasks are in the fragment. A task
/// that captures a value with `on abort` passes the check; a task that
/// captures a value with no `on abort` fails it (W0602: the scope can
/// cancel the task before it runs).
#[test]
fn task_starts_are_in_the_fragment() {
    let (name, src) = corpus()
        .into_iter()
        .find(|(n, _)| n == "161_task_captures.wf")
        .expect("program 161 exists");
    let vs = verdicts(&name, &src, None);
    for (f, v) in &vs {
        eprintln!("{f}: {v:?}");
    }
    let of =
        |f: &str| -> Vec<&Verdict> { vs.iter().filter(|(n, _)| n == f).map(|(_, v)| v).collect() };
    for clean in ["task_owns_lock", "task_makes", "branch_owns_lock"] {
        let v = of(clean);
        assert!(
            !v.is_empty() && v.iter().all(|v| **v == Verdict::Accepted),
            "`{clean}`: {v:?}"
        );
    }
    for bad in [
        "task_owns",
        "task_owns_alone",
        "task_owns_local",
        "branch_owns",
    ] {
        let v = of(bad);
        assert!(v.iter().any(|v| **v == Verdict::Rejected), "`{bad}`: {v:?}");
        assert!(
            v.iter()
                .all(|v| matches!(v, Verdict::Accepted | Verdict::Rejected)),
            "`{bad}`: {v:?}"
        );
    }
}

/// Programs 124 and 120: a body with a local handler whose clause stops an
/// abort is in the fragment (`docs/plan/core-ir.md`, "Effects model:
/// handlers that stop an abort as built"). The mirror runs the handled
/// body under a `handle`: a value of the site that the handled body does
/// not touch is not in the frame that the abort unwinds (`inline_abort`
/// passes), a value of the handled body with no `on abort` is
/// (`inside_abort` fails, W0602), and a clause that aborts past the body
/// reaches the site too (`clause_fails` fails, W0602). In `undo_caught`
/// the `handle` moves the task into the handled body, which joins it.
#[test]
fn stopped_aborts_are_in_the_fragment() {
    let find = |file: &str| {
        corpus()
            .into_iter()
            .find(|(n, _)| n == file)
            .expect("the program exists")
    };
    let (name, src) = find("124_local_suspends.wf");
    let vs = verdicts(&name, &src, None);
    for (f, v) in &vs {
        eprintln!("{f}: {v:?}");
    }
    let of =
        |f: &str| -> Vec<&Verdict> { vs.iter().filter(|(n, _)| n == f).map(|(_, v)| v).collect() };
    let entry = |f: &str| of(f).first().copied();
    assert_eq!(entry("inline_abort"), Some(&Verdict::Accepted));
    assert_eq!(entry("inside_abort"), Some(&Verdict::Rejected));
    assert_eq!(entry("clause_fails"), Some(&Verdict::Rejected));
    let (name, src) = find("120_on_abort_effects.wf");
    let vs = verdicts(&name, &src, None);
    let undo: Vec<&Verdict> = vs
        .iter()
        .filter(|(n, _)| n == "undo_caught")
        .map(|(_, v)| v)
        .collect();
    assert_eq!(undo.first().copied(), Some(&Verdict::Accepted), "{undo:?}");
    // The mirror of `undo_caught` moves the task into the handled body.
    let c = check_source(&name, &src, Options::from_markers(&src));
    let built = weft_sema::irbuild::build(&c.analysis);
    let (prog, comps) = weft_sema::factgen::components_built(&c.analysis, built);
    let comp = comps
        .expect("the components exist")
        .into_iter()
        .find(|c| c.facts.name == "undo_caught")
        .expect("`undo_caught` has a component");
    let m = eff_mirrors(&prog.program, &prog.tys, &comp)
        .expect("the mirrors exist")
        .swap_remove(0)
        .mirror
        .expect("the entry body is in the fragment");
    assert_eq!(m.handled.len(), 1);
    assert!(moves_into_a_handle(&m));
}

/// A linear value of the site that a clause makes live and a later clause
/// ends, in a handled body that a clause of `Fail` stops. The value is a
/// variable of the site: the abort does not unwind it, so it can be live
/// after the `handle`. The mirror keeps the value in the frame of the site
/// and acquires it after the call of the handled body, as for a value that
/// the handled body only binds. The validation (`eff_refines`) checks each
/// node of the handled body: the value has no slot there, so no rule of
/// the facts can hold for it at those nodes (`spec_direct`).
///
/// - `renew`: the clause of `one` moves `t` and gives it a new value, the
///   clause of `two` moves it and gives it `None`. The site consumes `t`
///   after the `handle`: the body is in.
/// - `over`: the clause of `one` gives the empty `t` a new value: the body
///   is in.
/// - The guards: in `raw` the value has no `on abort`, so an abort past the
///   function cannot finish it (W0602); in `left` the site does not consume
///   `t` after the `handle` (W0601). The checker and the check reject both.
///
/// The callee can fail between `one` and `two`, so the abort is at `Main`
/// of the call while `t` is live. (For a callee that fails only after both
/// runs, see `a_value_that_the_runs_end_before_a_stop_is_in_the_fragment`.)
#[test]
fn a_value_that_a_stopped_handled_body_makes_live_and_ends_is_in_the_fragment() {
    let src = "linear struct Tx { id: u64 }
    on abort = rollback
fn rollback(tx: Tx) { let Tx(i) = tx }
fn begin(n: u64) -> Tx { Tx { id: n } }
fn eat(o: Option<Tx>) { match o { Some(x) => rollback(x), None => () } }
linear struct Raw { id: u64 }
fn raw(n: u64) -> Raw { Raw { id: n } }
fn eat_raw(o: Option<Raw>) { match o { Some(x) => { let Raw(i) = x }, None => () } }
effect Ops { fn one(), fn two() }
fn fail_if(c: bool) / fail { if c { fail(\"x\") } }
fn both_fail() / Ops, fail { one(); fail_if(true); two(); fail(\"x\") }
fn renew() {
    let t: Option<Tx> = None
    handle Fail { fn fail(m) { print(m) } } in {
    handle Ops {
        fn one() { eat(t); t = Some(begin(2)); resume(()) }
        fn two() { eat(t); t = None; resume(()) }
    } in { both_fail() }
    }
    eat(t)
}
fn over() {
    let t: Option<Tx> = None
    handle Fail { fn fail(m) { print(m) } } in {
    handle Ops {
        fn one() { t = Some(begin(3)); resume(()) }
        fn two() { eat(t); t = None; resume(()) }
    } in { both_fail() }
    }
    eat(t)
}
fn raw_out() / fail {
    let t: Option<Raw> = None
    handle Fail { fn fail(m) { print(m) } } in {
    handle Ops {
        fn one() { t = Some(raw(3)); resume(()) }
        fn two() { eat_raw(t); t = None; fail(\"y\"); resume(()) }
    } in { both_fail() }
    }
    eat_raw(t)
}
fn left() {
    let t: Option<Tx> = None
    handle Fail { fn fail(m) { print(m) } } in {
    handle Ops {
        fn one() { eat(t); t = Some(begin(2)); resume(()) }
        fn two() { eat(t); t = None; resume(()) }
    } in { both_fail() }
    }
}
fn main() {
    handle Fail { fn fail(m) { print(m) } } in { raw_out() }
}
";
    let mut mu = [(0, 0); 20];
    let vs = verdicts("t.wf", src, Some(&mut mu));
    let entry = |f: &str| {
        vs.iter()
            .find(|(n, _)| n == f)
            .map(|(_, v)| v)
            .expect("the function has a body")
    };
    for f in ["renew", "over"] {
        assert_eq!(entry(f), &Verdict::Accepted, "`{f}`");
    }
    for f in ["raw_out", "left"] {
        assert!(
            matches!(entry(f), Verdict::Rejected | Verdict::Out(_)),
            "`{f}`: {:?}",
            entry(f)
        );
    }
    assert!(mu.iter().map(|m| m.0).sum::<usize>() > 0, "no mutation");
    assert!(
        mu.iter().all(|m| m.0 == m.1),
        "a mutation that the check does not see: {mu:?}"
    );
}

/// A linear value of the site that the handled body itself gives a new
/// value and moves, with an abort point between them that a clause stops
/// (`kept_by_stop` of the glue). The `handle` moves the value into the
/// handled body, so the mirror unwinds it at the stop: the checker also
/// needs `on abort` for it there (W0602). The site acquires the value
/// after the call of the handled body (`Frame::lifts`), and the handled
/// body gives a live value back at its end. A new value in the handled
/// body first ends the value that the site acquires for an empty variable.
///
/// - `live`: `t` is live at the stop, and the handled body consumes it
///   after the stop. The site consumes `t` after the `handle`: the body is
///   in.
/// - `renew`: `t` is live before the `handle`, and the handled body gives
///   it a new value before the stop and keeps it to its end: the body is
///   in.
/// - `gone`: the handled body consumes `t` before the stop, and the site
///   leaves it: the body is in.
/// - `past`: as `live`, with a handler of `Stop` that stops the abort, and
///   an abort past the function while `t` is live: the body is in.
/// - `pre`: `t` is live before the `handle` and at the stop, and the
///   handled body moves it after the stop: the body is in.
/// - `nested`: the stop is to a site inside the handled body that gives
///   `t` its value. That handled body gets `t` back after the inner
///   `handle`, and gives it back to the site at its end: the body is in.
/// - `raw_live`, `raw_renew`, `raw_pre`: as `live`, `renew` and `pre`,
///   with a value with no `on abort`. Each abort of the call goes to a
///   local handler, so the checker spares `t` there (`spared_at`). The
///   value is in a kept slot of the handled body (`EffSig::kept`): at a
///   call that passes up only the capability of the handler of the body,
///   it needs no `on abort`, and the stop gives it back to the site. The
///   body is in.
/// - `raw_nested`: as `nested`, with a value with no `on abort`: the body
///   is in. `raw_outer`: the abort in the inner handled body goes to the
///   outer handler: the body is in. `raw_nest`: the inner handled body
///   takes `t`, and the abort of `fail_if(d)` goes to the outer handler.
///   The capability of the outer handler is a stop capability of the inner
///   handled body (`EffSig::stops`): the body is in.
/// - The guards: in `raw_past` the value has no `on abort` and an abort
///   goes past the function while it is live (W0602); in `left` the site
///   does not consume `t` after the `handle` (W0601). The checker and the
///   check reject both.
#[test]
fn a_value_that_a_handled_body_makes_live_and_moves_across_a_stop_is_in_the_fragment() {
    let src = "linear struct Tx { id: u64 }
    on abort = rollback
fn rollback(tx: Tx) { let Tx(i) = tx }
fn begin(n: u64) -> Tx { Tx { id: n } }
fn eat(o: Option<Tx>) { match o { Some(x) => rollback(x), None => () } }
linear struct Raw { id: u64 }
fn raw(n: u64) -> Raw { Raw { id: n } }
fn eat_raw(o: Option<Raw>) { match o { Some(x) => { let Raw(i) = x }, None => () } }
effect Stop { fn stop() }
fn fail_if(c: bool) / fail { if c { fail(\"x\") } }
fn stop_if(c: bool) / Stop { if c { stop() } }
fn live(c: bool) {
    let t: Option<Tx> = None
    handle Fail { fn fail(m) { print(m) } } in {
        t = Some(begin(2))
        fail_if(c)
        eat(t)
        t = None
    }
    eat(t)
}
fn renew(c: bool) {
    let t = Some(begin(1))
    handle Fail { fn fail(m) { print(m) } } in {
        eat(t)
        t = Some(begin(2))
        fail_if(c)
    }
    eat(t)
}
fn gone(c: bool) {
    let t: Option<Tx> = None
    handle Fail { fn fail(m) { print(m) } } in {
        t = Some(begin(2))
        eat(t)
        t = None
        fail_if(c)
    }
}
fn past(c: bool, d: bool) / fail {
    let t: Option<Tx> = None
    handle Stop { fn stop() { print(1) } } in {
        t = Some(begin(2))
        stop_if(c)
        fail_if(d)
        eat(t)
        t = None
    }
    eat(t)
}
fn pre(c: bool) {
    let t = Some(begin(1))
    handle Fail { fn fail(m) { print(m) } } in {
        fail_if(c)
        eat(t)
        t = None
    }
    eat(t)
}
fn nested(c: bool) {
    let t: Option<Tx> = None
    handle Fail { fn fail(m) { print(m) } } in {
        t = Some(begin(2))
        handle Stop { fn stop() { print(1) } } in {
            stop_if(c)
            eat(t)
            t = None
        }
    }
    eat(t)
}
fn raw_live(c: bool) {
    let t: Option<Raw> = None
    handle Fail { fn fail(m) { print(m) } } in {
        t = Some(raw(2))
        fail_if(c)
        eat_raw(t)
        t = None
    }
    eat_raw(t)
}
fn raw_renew(c: bool) {
    let t = Some(raw(1))
    handle Fail { fn fail(m) { print(m) } } in {
        eat_raw(t)
        t = Some(raw(2))
        fail_if(c)
    }
    eat_raw(t)
}
fn raw_pre(c: bool) {
    let t = Some(raw(1))
    handle Fail { fn fail(m) { print(m) } } in {
        fail_if(c)
        eat_raw(t)
        t = None
    }
    eat_raw(t)
}
fn raw_nested(c: bool) {
    let t: Option<Raw> = None
    handle Fail { fn fail(m) { print(m) } } in {
        t = Some(raw(2))
        handle Stop { fn stop() { print(1) } } in {
            stop_if(c)
            eat_raw(t)
            t = None
        }
    }
    eat_raw(t)
}
fn raw_outer(c: bool) {
    let t: Option<Raw> = None
    handle Fail { fn fail(m) { print(m) } } in {
        t = Some(raw(2))
        handle Stop { fn stop() { print(1) } } in {
            fail_if(c)
            eat_raw(t)
            t = None
        }
    }
    eat_raw(t)
}
fn raw_nest(c: bool, d: bool) {
    let t: Option<Raw> = None
    handle Fail { fn fail(m) { print(m) } } in {
        handle Stop { fn stop() { print(1) } } in {
            t = Some(raw(2))
            stop_if(c)
            fail_if(d)
            eat_raw(t)
            t = None
        }
    }
    eat_raw(t)
}
fn raw_past(c: bool, d: bool) / fail {
    let t: Option<Raw> = None
    handle Stop { fn stop() { print(1) } } in {
        t = Some(raw(2))
        stop_if(c)
        fail_if(d)
        eat_raw(t)
        t = None
    }
    eat_raw(t)
}
fn left(c: bool) {
    let t: Option<Tx> = None
    handle Fail { fn fail(m) { print(m) } } in {
        t = Some(begin(2))
        fail_if(c)
        eat(t)
        t = None
    }
}
fn main() {
    live(true)
    renew(true)
    gone(true)
    handle Fail { fn fail(m) { print(m) } } in { past(true, false) }
}
";
    // The mutations run on each body but `gone`: in `gone` the value is
    // never live in the frame of the site (the site acquires it for the
    // `handle` only), so a loss of its slot there loses no fact.
    let mut mu = [(0, 0); 20];
    let (a, b) = (
        src.find("fn gone(").expect("`gone` is in the source"),
        src.find("fn past(").expect("`past` is in the source"),
    );
    let no_gone = format!("{}{}", &src[..a], &src[b..]).replace("    gone(true)\n", "");
    let vs = verdicts("t.wf", &no_gone, Some(&mut mu));
    let all = verdicts("t.wf", src, None);
    let entry = |f: &str| {
        all.iter()
            .find(|(n, _)| n == f)
            .map(|(_, v)| v)
            .expect("the function has a body")
    };
    for f in [
        "live",
        "renew",
        "gone",
        "past",
        "pre",
        "nested",
        "raw_live",
        "raw_renew",
        "raw_pre",
        "raw_nested",
        "raw_outer",
        "raw_nest",
    ] {
        assert_eq!(entry(f), &Verdict::Accepted, "`{f}`");
    }
    assert!(vs.iter().all(|(n, _)| n != "gone"));
    for f in ["raw_past", "left"] {
        assert!(
            matches!(entry(f), Verdict::Rejected | Verdict::Out(_)),
            "`{f}`: {:?}",
            entry(f)
        );
    }
    assert!(mu.iter().map(|m| m.0).sum::<usize>() > 0, "no mutation");
    // The kept slots of `raw_live`, `raw_renew`, `raw_pre`, `raw_nested` and
    // `raw_nest`.
    for m in &mu[8..11] {
        assert!(m.0 >= 5, "few kept slots and stop capabilities: {mu:?}");
    }
    assert!(
        mu.iter().all(|m| m.0 == m.1),
        "a mutation that the check does not see: {mu:?}"
    );
}

/// The handlers whose clauses only resume, on the effects mirror. A local
/// handler spares the values outside its handled body (`spared_at`). When
/// the mirror of a body fails for that reason, the handled body of each such
/// handler gets a frame of its own: a suspension to the handler passes up
/// its capability, not `A` or `M`, so the model checks only the values of
/// that frame.
///
/// - `quiet_clause`: a `once` handler, and `t` lives outside the handled
///   body: the body is in.
/// - `resumed_consumes`: the handled body takes `t`, which has `on abort`.
///   The `once` operation is an abort point of the frame: the body is in.
/// - `local_inner`: a `multi` handler inside a clause spares the
///   continuation of the clause: the clause body is in.
/// - `no_abort`: the handled body takes `l`, which has no `on abort`. The
///   checker spares `l` at the `once` operation. The frame of the handled
///   body is `near` (its handler resumes first), and the operation is a
///   `Perform` through its own capability, with no abort rule (the near
///   capabilities of the effects model): the body is in. Before the near
///   capabilities, the model counted `l`, and the body was out.
/// - `inline_multi`: `l` has no `on abort` and lives outside the handled
///   body of a `multi` handler. The `Post` node of the `handle` can abort,
///   but the handler spares `l` there (`spared_at`), so the validation
///   (`eff_refines`) needs no abort point for it: the body is in.
///
/// The mutations of the corpus test make the check fail on each body that
/// is in.
#[test]
fn the_handled_body_of_a_resuming_local_handler_has_a_frame() {
    let src = "effect Choice { multi fn choose() -> bool }
effect Log { fn log(msg: String) }
effect Op { fn op() }
effect Pick { multi fn pick() -> bool }
linear struct Token { id: u64 }
    on abort = spend
linear struct Lk { id: u64 }
fn spend(t: Token) { let Token(i) = t }
fn unlock(l: Lk) { let Lk(i) = l }
fn mint() -> Token { Token { id: 1 } }
fn quiet_clause() {
    let t = mint()
    handle Log { fn log(m) { resume(()) } } in log(\"x\")
    spend(t)
}
fn resumed_consumes() {
    let t = mint()
    handle Op { fn op() { resume(()) } } in {
        op()
        spend(t)
    }
}
fn local_inner() {
    handle Log {
        fn log(m) {
            resume(())
            handle Choice { fn choose() { resume(true); resume(false) } } in {
                let b = choose()
            }
        }
    } in log(\"x\")
}
fn no_abort() {
    let l = Lk { id: 2 }
    handle Op { fn op() { resume(()) } } in {
        op()
        unlock(l)
    }
}
fn inline_multi() {
    let l = Lk { id: 2 }
    handle Pick { fn pick() { resume(true); resume(false) } } in {
        let b = pick()
    }
    unlock(l)
}
fn main() {}
";
    let mut mu = [(0, 0); 20];
    let vs = verdicts("t.wf", src, Some(&mut mu));
    let of =
        |f: &str| -> Vec<&Verdict> { vs.iter().filter(|(n, _)| n == f).map(|(_, v)| v).collect() };
    for f in [
        "quiet_clause",
        "resumed_consumes",
        "local_inner",
        "inline_multi",
        "no_abort",
    ] {
        let v = of(f);
        assert!(v.len() > 1, "`{f}`: {v:?}");
        assert!(v.iter().all(|v| **v == Verdict::Accepted), "`{f}`: {v:?}");
    }
    assert!(mu.iter().map(|m| m.0).sum::<usize>() > 0, "no mutation");
    // The near frame of `no_abort`: with no flag `near`, the check fails.
    assert!(mu[11].0 > 0, "no near flag to clear: {mu:?}");
    assert!(
        mu.iter().all(|m| m.0 == m.1),
        "a mutation that the check does not see: {mu:?}"
    );
}

/// The copies of a `multi` resume (`Phase::Copy`) on the effects mirror.
///
/// - `resume_first`: a later `resume` of `choose` runs the code after the
///   `handle` again, through a copy of it (`nodes::ROW`). That copy is not
///   an abort path: the body is in.
/// - `spent_before`: a `Copy` node binds each variable of the copied
///   frames, also `t` of the entry body. The `M` capability of the stub call
///   that runs the clause is the copy: the body is in.
/// - The guard: in `at_resume_clause` the `choose` of a second run of the
///   clause copies the frame of the first run, where `t` is live. The
///   mirror fails the check there, so the clause body stays out with the
///   reason of before.
///
/// The mutations of the corpus test make the check fail on each body that
/// is in.
#[test]
fn the_copies_of_a_multi_resume_are_under_the_m_capability() {
    let src = "effect Choice { multi fn choose() -> bool }
effect Log { fn log(msg: String) }
linear struct Token { id: u64 }
    on abort = spend
fn spend(t: Token) { let Token(i) = t }
fn mint() -> Token { Token { id: 1 } }
fn resume_first() / Choice {
    handle Log {
        fn log(m) {
            resume(())
            let b = choose()
        }
    } in log(\"x\")
}
fn spent_before() / Choice {
    let t = mint()
    spend(t)
    handle Log { fn log(m) { let b = choose() } } in log(\"x\")
}
fn at_resume_clause() / Choice {
    handle Log {
        fn log(m) {
            let t = mint()
            resume(())
            spend(t)
            let b = choose()
        }
    } in {
        log(\"x\")
        log(\"y\")
    }
}
fn main() {}
";
    let mut mu = [(0, 0); 20];
    let vs = verdicts("t.wf", src, Some(&mut mu));
    let of =
        |f: &str| -> Vec<&Verdict> { vs.iter().filter(|(n, _)| n == f).map(|(_, v)| v).collect() };
    for f in ["resume_first", "spent_before"] {
        let v = of(f);
        assert!(v.len() > 1, "`{f}`: {v:?}");
        assert!(v.iter().all(|v| **v == Verdict::Accepted), "`{f}`: {v:?}");
    }
    let v = of("at_resume_clause");
    assert_eq!(
        v.iter()
            .filter(|v| ***v == Verdict::Out("a linear value that another body shares"))
            .count(),
        1,
        "{v:?}"
    );
    assert!(mu.iter().map(|m| m.0).sum::<usize>() > 0, "no mutation");
    assert!(
        mu.iter().all(|m| m.0 == m.1),
        "a mutation that the check does not see: {mu:?}"
    );
}

/// A handler of an effect with a `multi` operation and a `once`
/// operation. The mirror copies a frame only at a node that performs the
/// `multi` operation, not at each node that performs an operation of the
/// handler.
///
/// - `held_stop`: the handled body holds `u` (with `on abort`) across the
///   `once` operation `mo`, whose clause stops. The `multi` operation `mm`
///   is not performed. The checker accepts it: the code after `mo` is not
///   reached, so it has no facts. The mirror must not copy the frame at
///   `mo`.
/// - `held_before_mm`: as `held_stop`, and the body performs `mm` after it
///   consumes `u`.
/// - `mm_then_held`: the body performs `mm` first, then holds `u` across
///   `mo`.
/// - `mm_branch_held`: the body performs `mm`, then holds `u` across a
///   `mo` in one branch.
/// - The guard: in `held_mm` the body holds `u` across `mm`. The checker
///   rejects it (W0503), and the mirror copies `u` at `mm`, so the body is
///   out.
///
/// The interpreter runs each body that is in with no fault.
#[test]
fn a_once_operation_of_a_handler_with_a_multi_operation_copies_no_frame() {
    let src = "linear struct Tx { id: u64 }
    on abort = rollback
fn rollback(tx: Tx) { let Tx(i) = tx }
fn begin(n: u64) -> Tx { Tx { id: n } }
fn eat(o: Option<Tx>) { match o { Some(x) => rollback(x), None => () } }
effect MO { multi fn mm() -> bool, fn mo() }
fn held_stop() {
    handle MO { fn mm() { resume(true); resume(false) } fn mo() { print(1) } } in {
        let u = Some(begin(2))
        mo()
        eat(u)
    }
}
fn held_before_mm() {
    handle MO { fn mm() { resume(true); resume(false) } fn mo() { print(1) } } in {
        let u = Some(begin(2))
        mo()
        eat(u)
        if mm() { print(3) }
    }
}
fn mm_then_held() {
    handle MO { fn mm() { resume(true); resume(false) } fn mo() { print(1) } } in {
        if mm() { print(3) }
        let u = Some(begin(2))
        mo()
        eat(u)
    }
}
fn mm_branch_held() {
    handle MO { fn mm() { resume(true); resume(false) } fn mo() { print(1) } } in {
        let b = mm()
        let u = Some(begin(4))
        if b { mo() }
        eat(u)
    }
}
fn held_mm() {
    handle MO { fn mm() { resume(true); resume(false) } fn mo() { print(1) } } in {
        let u = Some(begin(2))
        if mm() { print(3) }
        eat(u)
    }
}
fn main() {}
";
    let mut mu = [(0, 0); 20];
    let vs = verdicts("t.wf", src, Some(&mut mu));
    let of =
        |f: &str| -> Vec<&Verdict> { vs.iter().filter(|(n, _)| n == f).map(|(_, v)| v).collect() };
    for f in [
        "held_stop",
        "held_before_mm",
        "mm_then_held",
        "mm_branch_held",
    ] {
        let v = of(f);
        assert!(!v.is_empty(), "`{f}`: {v:?}");
        assert!(v.iter().all(|v| **v == Verdict::Accepted), "`{f}`: {v:?}");
    }
    // The handled body of `held_mm` copies `u` at `mm`: it is not in.
    let v = of("held_mm");
    assert_eq!(
        v.first().copied(),
        Some(&Verdict::Out("a linear value that another body shares")),
        "`held_mm`: {v:?}"
    );
    assert!(
        !v.iter().any(|v| matches!(v, Verdict::Disagreement(_))),
        "`held_mm`: {v:?}"
    );
    assert!(mu.iter().map(|m| m.0).sum::<usize>() > 0, "no mutation");
    assert!(
        mu.iter().all(|m| m.0 == m.1),
        "a mutation that the check does not see: {mu:?}"
    );
}

/// A read of a linear value of a frame in another body (track P, gap 7).
///
/// - `closure_reads` and `clause_reads`: a closure body or a clause body
///   only reads `tx` (a `uses` fact in that body). The read does not change
///   the value, so the mirror of the body of `tx` does not need it: the
///   body is in. The map of the other body covers the node of the read, and
///   `eff_moves_rest` checks W0302 there on the facts.
/// - `clause_after_move`: the clause reads `tx` after the body moves it.
///   The checker rejects it with W0302 at the `perform` (the node where
///   the clause runs has a `uses` fact of what the clause reads). The
///   mirror of the body has no use there, so `eff_moves_rest` rejects the
///   body on the facts: a rejection, not an acceptance.
/// - `clause_moves`: the clause moves `t` (a `moved_at` fact in another
///   body). The facts give the move also at the `perform`, so the mirror
///   takes the slot there: the body is in
///   (`a_move_in_a_clause_is_a_move_at_the_perform`).
///
/// The mutations of the corpus test make the check fail on each body that
/// is in.
#[test]
fn a_read_of_a_linear_value_in_another_body_is_in_the_fragment() {
    let src = "effect Note { fn note(n: u64) }
linear struct Tx { id: u64 }
    on abort = rollback
fn rollback(tx: Tx) { let Tx(i) = tx }
fn begin() -> Tx { Tx { id: 1 } }
fn closure_reads() {
    let tx = begin()
    let f = || print(tx.id)
    f()
    f()
    rollback(tx)
}
fn clause_reads() {
    let tx = begin()
    handle Note { fn note(n) { print(tx.id)
        resume(()) } } in note(1)
    rollback(tx)
}
fn clause_after_move() {
    let tx = begin()
    rollback(tx)
    handle Note { fn note(n) { print(tx.id)
        resume(()) } } in note(1)
}
fn clause_moves() {
    let t = begin()
    handle Note { fn note(x) { rollback(t); resume(()) } } in { note(1) }
}
fn main() {}
";
    let mut mu = [(0, 0); 20];
    let vs = verdicts("t.wf", src, Some(&mut mu));
    let of =
        |f: &str| -> Vec<&Verdict> { vs.iter().filter(|(n, _)| n == f).map(|(_, v)| v).collect() };
    for f in ["closure_reads", "clause_reads", "clause_moves"] {
        let v = of(f);
        assert!(v.len() > 1, "`{f}`: {v:?}");
        assert!(v.iter().all(|v| **v == Verdict::Accepted), "`{f}`: {v:?}");
    }
    let v = of("clause_after_move");
    assert!(v.contains(&&Verdict::OnFacts), "{v:?}");
    assert!(mu.iter().map(|m| m.0).sum::<usize>() > 0, "no mutation");
    assert!(
        mu.iter().all(|m| m.0 == m.1),
        "a mutation that the check does not see: {mu:?}"
    );
}

/// A linear value with no `on abort` that moves into a block or a closure
/// at a node that also starts a task (the block starts it) is in the
/// fragment when no task of the node captures such a value: a cancel of the
/// task loses no linear value, and the W0602 rule of a task start does not
/// hold. The block or the closure consumes the value in its own body
/// (`163_task_starts`). A task that captures the value stays a rejection.
#[test]
fn a_value_that_moves_into_a_block_that_starts_a_task_is_in_the_fragment() {
    let src = "linear struct Tx { id: u64 }
fn begin(n: u64) -> Tx { Tx { id: n } }
fn commit(t: Tx) { let Tx(i) = t; print(\"commit {i}\") }
effect Give { fn give(t: Tx) }
fn block_starts_task() / async, clock, fail {
    scope { s =>
        let tx = begin(1)
        with_timeout(1.s) {
            let t = s.spawn(|| commit(tx))
            t.join()
        }
    }
}
fn block_then_task() / async, clock, fail {
    scope { s =>
        let tx = begin(3)
        with_timeout(1.s) {
            commit(tx)
            s.spawn(|| print(\"notify\"))
            print(\"committed\")
        }
    }
}
fn closure_then_task() / async {
    scope { s =>
        let tx = begin(4)
        let f = || {
            commit(tx)
            s.spawn(|| print(\"notify\"))
        }
        f()
    }
}
fn clause_then_task() / async {
    scope { s =>
        let tx = begin(5)
        handle Give {
            fn give(t) {
                commit(t)
                s.spawn(|| print(\"notify\"))
                resume(())
            }
        } in give(tx)
    }
}
fn main() {}
";
    let mut mu = [(0, 0); 20];
    let vs = verdicts("t.wf", src, Some(&mut mu));
    let of =
        |f: &str| -> Vec<&Verdict> { vs.iter().filter(|(n, _)| n == f).map(|(_, v)| v).collect() };
    for f in ["block_then_task", "closure_then_task", "clause_then_task"] {
        let v = of(f);
        assert!(!v.is_empty(), "`{f}`: {v:?}");
        assert!(v.iter().all(|v| **v == Verdict::Accepted), "`{f}`: {v:?}");
    }
    let v = of("block_starts_task");
    assert!(v.contains(&&Verdict::Rejected), "{v:?}");
    assert!(mu.iter().map(|m| m.0).sum::<usize>() > 0, "no mutation");
    assert!(
        mu.iter().all(|m| m.0 == m.1),
        "a mutation that the check does not see: {mu:?}"
    );
}

/// A `resume` passes up only what the handled body can do (track P, the
/// `rups` of a clause).
///
/// - `once_only`: the clause holds `t` across its `resume`, then performs
///   `choose`. The handled body performs `log` one time and returns. So
///   the `resume` passes up no capability that the body uses after it: the
///   facts have no abort and no copy at the `resume`. The mirror of the
///   clause body gives `rups` of the clause from the facts, and the
///   handled body is quiet (it returns after its perform). The body is in.
/// - The guard: in `twice` the handled body performs `log` two times. It
///   is not quiet, so the mirror keeps the whole environment at the
///   `resume`, and the clause body stays out with the reason of before.
///
/// The mutations of the corpus test make the check fail on each body that
/// is in.
#[test]
fn a_resume_passes_up_only_what_the_facts_give() {
    let src = "effect Choice { multi fn choose() -> bool }
effect Log { fn log(msg: String) }
linear struct Token { id: u64 }
    on abort = spend
fn spend(t: Token) { let Token(i) = t }
fn mint() -> Token { Token { id: 7 } }
fn once_only() / Choice {
    handle Log {
        fn log(m) {
            let t = mint()
            resume(())
            spend(t)
            let b = choose()
        }
    } in log(\"x\")
}
fn twice() / Choice {
    handle Log {
        fn log(m) {
            let t = mint()
            resume(())
            spend(t)
            let b = choose()
        }
    } in {
        log(\"x\")
        log(\"y\")
    }
}
fn main() {}
";
    let mut mu = [(0, 0); 20];
    let vs = verdicts("t.wf", src, Some(&mut mu));
    let of =
        |f: &str| -> Vec<&Verdict> { vs.iter().filter(|(n, _)| n == f).map(|(_, v)| v).collect() };
    let v = of("once_only");
    assert!(v.len() > 1, "{v:?}");
    assert!(v.iter().all(|v| **v == Verdict::Accepted), "{v:?}");
    let v = of("twice");
    assert!(v.iter().any(|v| **v != Verdict::Accepted), "{v:?}");
    assert!(mu.iter().map(|m| m.0).sum::<usize>() > 0, "no mutation");
    assert!(
        mu.iter().all(|m| m.0 == m.1),
        "a mutation that the check does not see: {mu:?}"
    );
}

/// A clause that moves a linear value of the body around its `handle`
/// (track P, `153_partial_linear` `clause_whole`).
///
/// The facts give the move of the clause also at the `perform` node of the
/// handled body (`moved_at` there). So the mirror of the body around the
/// `handle` takes the slot of the value at the `perform`. The move at the
/// node of the clause body is in the map of the clause body, and
/// `eff_moves_rest` checks W0302 there on the facts.
///
/// - `clause_whole`: the handled body performs one time. Both bodies are
///   in.
/// - `never`: the handled body does not perform. The value is live at the
///   end of the body (W0601). Body 0 is not accepted.
/// - `twice`: the handled body performs two times. The second run of the
///   clause moves the value again (W0302). Body 0 is not accepted.
/// - `some_paths`: the clause moves the value only on one path. The value
///   is live after the `handle` on the other path (W0601,
///   `272_clause_some_paths`). Body 0 is not accepted.
///
/// The mutations of the corpus test make the check fail on each body that
/// is in.
#[test]
fn a_move_in_a_clause_is_a_move_at_the_perform() {
    let src = "effect Note { fn note(x: u64) }
linear struct Tx { id: u64 }
    on abort = rollback
fn rollback(tx: Tx) { let Tx(i) = tx }
fn begin(n: u64) -> Tx { Tx { id: n } }
fn clause_whole() {
    let t = (begin(1), begin(2))
    handle Note { fn note(x) { let (a, b) = t; rollback(a); rollback(b); resume(()) } } in { note(1) }
}
fn never() {
    let t = begin(1)
    handle Note { fn note(x) { rollback(t); resume(()) } } in { print(1) }
}   //~ W0601
fn twice() {
    let t = begin(1)
    handle Note { fn note(x) { rollback(t); resume(()) } } in { note(1); note(2) }   //~ W0302
}
fn some_paths(c: bool) {
    let t = begin(1)
    handle Note { fn note(x) { if c { rollback(t) }; resume(()) } } in { note(1) }
}   //~ W0601
fn main() {}
";
    let mut mu = [(0, 0); 20];
    let vs = verdicts("t.wf", src, Some(&mut mu));
    let of =
        |f: &str| -> Vec<&Verdict> { vs.iter().filter(|(n, _)| n == f).map(|(_, v)| v).collect() };
    let v = of("clause_whole");
    assert!(v.len() > 1, "{v:?}");
    assert!(v.iter().all(|v| **v == Verdict::Accepted), "{v:?}");
    // Body 0 (the body around the `handle`) is not accepted. The clause
    // body has no error of its own.
    for f in ["never", "twice", "some_paths"] {
        let v = of(f);
        assert!(
            v.first().is_some_and(|b| **b != Verdict::Accepted),
            "`{f}`: {v:?}"
        );
        assert!(
            !v.iter()
                .any(|v| matches!(v, Verdict::Disagreement(_) | Verdict::CheckerOnly)),
            "`{f}`: {v:?}"
        );
    }
    assert!(mu.iter().map(|m| m.0).sum::<usize>() > 0, "no mutation");
    assert!(
        mu.iter().all(|m| m.0 == m.1),
        "a mutation that the check does not see: {mu:?}"
    );
}

/// A clause that moves a linear value of the body around its `handle` and
/// then binds a new value to it (track P, `273_clause_rebind`).
///
/// The value is live after the node that runs the clause: the facts give
/// neither the move nor the new binding to that node
/// (`factgen::handlers`). Before, the checker found W0601 and W0302 there.
/// The mirror of the clause body gives the value back at its end.
///
/// - `rebind`, `rebind_twice`, `rebind_no_resume`: the checker has no
///   error, and each body is in.
/// - `rebind_if`: the clause binds the new value only on the path that
///   moves the value. The checker has no error. The clause body is out
///   (the mirror holds the value on one path only), but no body is a
///   disagreement.
/// - `over`, `half`, `leak`, `branch_over`: the errors stay.
#[test]
fn a_clause_that_binds_a_value_of_the_site_again_gives_it_back() {
    let src = "effect Note { fn note(x: u64) }
linear struct Tx { id: u64 }
    on abort = rollback
fn rollback(tx: Tx) { let Tx(i) = tx }
fn begin(n: u64) -> Tx { Tx { id: n } }
fn rebind() {
    let t = begin(1)
    handle Note { fn note(x) { rollback(t); t = begin(2); resume(()) } } in { note(1) }
    rollback(t)
}
fn rebind_twice() {
    let t = begin(1)
    handle Note { fn note(x) { rollback(t); t = begin(x); resume(()) } } in { note(2); note(3) }
    rollback(t)
}
fn rebind_no_resume() {
    let t = begin(1)
    handle Note { fn note(x) { rollback(t); t = begin(2) } } in { note(1) }
    rollback(t)
}
fn rebind_if(c: bool) {
    let t = begin(1)
    handle Note { fn note(x) { if c { rollback(t); t = begin(2) }; resume(()) } } in { note(1) }
    rollback(t)
}
fn over() {
    let t = begin(1)
    handle Note { fn note(x) { t = begin(2); resume(()) } } in { note(1) }   //~ W0601
    rollback(t)
}
fn half(c: bool) {
    let t = begin(1)
    handle Note { fn note(x) { rollback(t); if c { t = begin(2) }; resume(()) } } in { note(1) }
    rollback(t)   //~ W0302
}
fn leak() {
    let t = begin(1)
    handle Note { fn note(x) { rollback(t); t = begin(2); resume(()) } } in { note(1) }
}   //~ W0601
fn branch_over(c: bool) {
    let t = begin(1)
    handle Note { fn note(x) { if c { rollback(t) }; t = begin(2); resume(()) } } in { note(1) }   //~ W0601
    rollback(t)
}
fn main() {}
";
    // The four bad functions have one error each. The others have none.
    let c = check_source("t.wf", src, Options::from_markers(src));
    let mut got: Vec<String> = c.diags.iter().map(|d| d.code.to_string()).collect();
    got.sort();
    assert_eq!(got, ["W0302", "W0601", "W0601", "W0601"], "{got:?}");
    let mut mu = [(0, 0); 20];
    let vs = verdicts("t.wf", src, Some(&mut mu));
    let of =
        |f: &str| -> Vec<&Verdict> { vs.iter().filter(|(n, _)| n == f).map(|(_, v)| v).collect() };
    for f in ["rebind", "rebind_twice", "rebind_no_resume"] {
        let v = of(f);
        assert!(v.len() > 1, "`{f}`: {v:?}");
        assert!(v.iter().all(|v| **v == Verdict::Accepted), "`{f}`: {v:?}");
    }
    assert!(
        !vs.iter()
            .any(|(_, v)| matches!(v, Verdict::Disagreement(_) | Verdict::CheckerOnly)),
        "{vs:?}"
    );
    assert!(mu.iter().map(|m| m.0).sum::<usize>() > 0, "no mutation");
    assert!(
        mu.iter().all(|m| m.0 == m.1),
        "a mutation that the check does not see: {mu:?}"
    );
}

/// A value of the site that the clause of `one` makes live and the clause of
/// `two` ends, in a handled body that a clause of `Fail` stops, and the
/// site does not consume it after the `handle`. The callee fails only after
/// both runs (an abort edge from `Ret`, `Summary::perform_twice_early`), so
/// `t` is `None` at the stop: the checker accepts the body, and it has a
/// proof.
///
/// The test does not count the mutations. The facts keep `t` live at no
/// node of the frame of the site. Thus a loss of `t` in that frame (an
/// erased value, a wrong `on abort`) changes no fact that `eff_refines`
/// reads, and the validation cannot find it. The mirror stays a proof of
/// the facts.
#[test]
fn a_value_that_the_runs_end_before_a_stop_is_in_the_fragment() {
    let src = "linear struct Tx { id: u64 }
    on abort = rollback
fn rollback(tx: Tx) { let Tx(i) = tx }
fn begin(n: u64) -> Tx { Tx { id: n } }
fn eat(o: Option<Tx>) { match o { Some(x) => rollback(x), None => () } }
effect Ops { fn one(), fn two() }
fn both_fail() / Ops, fail { one(); two(); fail(\"x\") }
fn left_empty() {
    let t: Option<Tx> = None
    handle Fail { fn fail(m) { print(m) } } in {
    handle Ops {
        fn one() { eat(t); t = Some(begin(2)); resume(()) }
        fn two() { eat(t); t = None; resume(()) }
    } in { both_fail() }
    }
}
fn main() { left_empty() }
";
    let vs = verdicts("t.wf", src, None);
    let v = vs
        .iter()
        .find(|(n, _)| n == "left_empty")
        .map(|(_, v)| v)
        .expect("the function has a body");
    assert_eq!(v, &Verdict::Accepted);
}

/// A local handler of an effect with a `multi` operation and a clause that
/// stops an abort (the effect `EFF_MIXED` of the glue). A copy of the
/// `multi` operation copies only the frames of the handled body, so the
/// facts spare the values of the site there (`spared_at`).
///
/// - `site`, `site2`, `site_after`: the site holds `t` across the copy and
///   the stop, directly or through one more call: the body is in.
/// - `raw_site`: as `site`, with a value with no `on abort`: the body is
///   in. The `Post` node of the `handle` (the rest of the handled body runs
///   again) gets no `A`.
/// - `before`: the site holds `t` with no `on abort`, and the handled body
///   holds a linear value only before the copy:
///   the body is in. The mutation `add a local copy` applies here.
/// - `inside`: the handled body holds a linear value across the copy
///   (W0503): the checker rejects it, and the body is not accepted.
/// - `held_stop`, `held_resume`: the handled body holds a value with `on
///   abort` across a `once` operation of a handler whose effect has a
///   `multi` operation, and no clause resumes more than once (no
///   `multi_at`). The clause of the `once` operation stops the abort or
///   resumes. The body is in: the glue tries the mirror with `once`
///   capabilities first, so the multi rule does not apply at the `once`
///   operation (review of PR #378).
#[test]
fn a_value_that_a_local_copy_spares_is_in_the_fragment() {
    let src = "linear struct Tx { id: u64 }
    on abort = rollback
fn rollback(tx: Tx) { let Tx(i) = tx }
fn begin(n: u64) -> Tx { Tx { id: n } }
fn eat(o: Option<Tx>) { match o { Some(x) => rollback(x), None => () } }
linear struct Raw { id: u64 }
fn raw(n: u64) -> Raw { Raw { id: n } }
fn eat_raw(o: Option<Raw>) { match o { Some(x) => { let Raw(i) = x }, None => () } }
effect M { multi fn mone() -> bool, fn mtwo() }
fn workm(c: bool) / M { if c { if mone() { print(1) } } else { mtwo() } }
fn workm2(c: bool) / M { workm(c) }
fn workma() / M { if mone() { mtwo() } }
effect MO { multi fn mm() -> bool, fn mo() }
fn held_stop() {
    handle MO { fn mm() { resume(true) } fn mo() { print(1) } } in {
        let u = Some(begin(2))
        mo()
        eat(u)
    }
}
fn held_resume() {
    handle MO { fn mm() { print(1) } fn mo() { resume(()) } } in {
        let u = Some(begin(2))
        mo()
        eat(u)
    }
}
fn site(c: bool) {
    let t = Some(begin(1))
    handle M { fn mone() { resume(true); resume(false) } fn mtwo() { print(1) } } in { workm(c) }
    eat(t)
}
fn site2(c: bool) {
    let t = Some(begin(1))
    handle M { fn mone() { resume(true); resume(false) } fn mtwo() { print(1) } } in { workm2(c) }
    eat(t)
}
fn site_after() {
    let t = Some(begin(1))
    handle M { fn mone() { resume(true); resume(false) } fn mtwo() { print(1) } } in { workma() }
    eat(t)
}
fn raw_site(c: bool) {
    let t = Some(raw(1))
    handle M { fn mone() { resume(true); resume(false) } fn mtwo() { print(1) } } in { workm(c) }
    eat_raw(t)
}
fn before(c: bool) {
    let t = Some(raw(1))
    handle M { fn mone() { resume(true); resume(false) } fn mtwo() { print(1) } } in {
        let u = Some(begin(2))
        print(1)
        eat(u)
        workm(c)
    }
    eat_raw(t)
}
fn inside(c: bool) {
    handle M { fn mone() { resume(true); resume(false) } fn mtwo() { print(1) } } in {
        let u = Some(begin(2))
        workm(c)   //~ W0503
        eat(u)
    }
}
fn main() { site(true) }
";
    let mut mu = [(0, 0); 20];
    let vs = verdicts("t.wf", src, Some(&mut mu));
    let entry = |f: &str| {
        vs.iter()
            .find(|(n, _)| n == f)
            .map(|(_, v)| v)
            .expect("the function has a body")
    };
    for f in [
        "site",
        "site2",
        "site_after",
        "raw_site",
        "before",
        "held_stop",
        "held_resume",
    ] {
        assert_eq!(entry(f), &Verdict::Accepted, "`{f}`");
    }
    assert_ne!(entry("inside"), &Verdict::Accepted, "`inside`");
    let local = MUTATIONS
        .iter()
        .position(|(n, _)| *n == "add a local copy")
        .expect("the mutation exists");
    assert!(mu[local].0 > 0, "no local copy: {mu:?}");
    assert!(
        mu.iter().all(|m| m.0 == m.1),
        "a mutation that the check does not see: {mu:?}"
    );
}
