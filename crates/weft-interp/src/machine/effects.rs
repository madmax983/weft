//! Effects: perform, resume, abort and unwinding.
//!
//! A perform finds the innermost lexical handler of its effect whose mark is on
//! the current task's stack. It moves the frames from that mark to the top into a
//! continuation, and runs the clause below them. `resume(v)` puts the frames back.
//! A clause that returns without a resume aborts the continuation: its frames
//! unwind and every live linear value in them gets `on abort`, innermost first.

use std::collections::{BTreeMap, VecDeque};
use std::rc::Rc;

use weft_sema::program::EffectId;
use weft_verified::lifecycle::{ContError, Continuation, LinState};

use super::{
    After, CodeFrame, ContRec, Flow, Frame, HandleMark, SimId, TaskResult, Timer, Unwind, Wait, R,
};
use crate::code::{UnwindStep, VarRef};
use crate::error::ErrorKind;
use crate::heap::{take_moved, SlotKind};
use crate::oracle::facts::{ClauseFrame, Over};
use crate::trace::{SuspendReason, TraceEvent};
use crate::value::{CellId, CodeId, ContId, HEnv, Place, TaskId, Value};

impl super::Machine<'_, '_> {
    /// Performs an effect operation with the lexical handlers `henv`.
    pub(crate) fn perform(
        &mut self,
        effect: EffectId,
        op: usize,
        args: Vec<Value>,
        henv: &HEnv,
    ) -> R<Flow> {
        let Some((idx, code, cells, outer)) = self.find_handler(effect, op, henv) else {
            return self.root_op(effect, op, args);
        };
        let multi = self
            .rt
            .prog
            .effects
            .get(effect.index())
            .and_then(|e| e.ops.get(op))
            .is_some_and(|o| o.multi);
        let frames = self.task().frames.split_off(idx);
        // A5 of the fact oracle: a node of the handled body runs the clause.
        // Each code frame above the mark, also a copied frame of a `multi`
        // continuation (stage O95, issue #95), with the IR location of the op
        // that it waits at and the frame directly above it.
        if let Some(fo) = self.facts.as_mut() {
            let above: Vec<ClauseFrame> = frames
                .iter()
                .enumerate()
                .filter_map(|(i, f)| match f {
                    Frame::Code(cf) => Some(ClauseFrame {
                        uid: cf.uid,
                        at: cf
                            .pc
                            .checked_sub(1)
                            .and_then(|p| cf.code.locs.get(p))
                            .map(|l| (l.body, l.block, l.stmt)),
                        over: over(&frames, i),
                    }),
                    _ => None,
                })
                .collect();
            let clause = self
                .rt
                .compiled
                .codes
                .get(code)
                .and_then(|c| c.locs.first())
                .map(|l| l.body);
            if let Err(m) = fo.clause_run(&above, clause, self.cur, op) {
                return Err(self.fault(m));
            }
        }
        // A4 of copies of the fact oracle: a later `resume` runs copies of
        // these frames again.
        if multi {
            if let Some(fo) = self.facts.as_mut() {
                let codes: Vec<(u64, &crate::code::Code, &[Option<CellId>])> = frames
                    .iter()
                    .filter_map(|f| match f {
                        Frame::Code(cf) => Some((cf.uid, cf.code.as_ref(), cf.slots.as_slice())),
                        _ => None,
                    })
                    .collect();
                let site = self.tasks.get(self.cur).and_then(|t| {
                    t.frames.iter().rev().find_map(|f| match f {
                        Frame::Code(cf) => Some((cf.uid, cf.code.as_ref(), cf.slots.as_slice())),
                        _ => None,
                    })
                });
                fo.multi_frames(&codes, site, &self.heap, self.cur);
            }
        }
        let k = self.conts.len();
        self.conts.push(ContRec {
            k: Continuation::new(multi),
            frames,
        });
        self.task().frames.push(Frame::Clause { cont: k });
        let mut args = args;
        args.push(Value::Cont(k));
        let f = self.code_frame(code, args, cells, outer)?;
        self.task().frames.push(Frame::Code(f));
        Ok(Flow::Continue)
    }

    /// Finds the handler mark and the clause for an operation.
    fn find_handler(
        &self,
        effect: EffectId,
        op: usize,
        henv: &HEnv,
    ) -> Option<(usize, CodeId, Rc<[CellId]>, HEnv)> {
        let frames = &self.tasks.get(self.cur)?.frames;
        for h in henv.handlers_for(effect) {
            let Some(idx) = frames
                .iter()
                .rposition(|f| matches!(f, Frame::Handle(m) if m.id == h))
            else {
                continue;
            };
            if let Some(Frame::Handle(m)) = frames.get(idx) {
                if let Some((_, code, cells)) = m.clauses.iter().find(|(o, _, _)| *o == op) {
                    return Some((idx, *code, Rc::clone(cells), m.outer.clone()));
                }
            }
        }
        None
    }

    /// Returns true if the mark of handler `id` is on the stack of the
    /// current task. A perform through the capability of a handler whose
    /// mark is not there stops the run (plan stage DEADCAP, ADR 0017): the
    /// handled body of the handler ended, or the perform runs on another
    /// task.
    pub(crate) fn handler_on_stack(&self, id: u64) -> bool {
        self.tasks.get(self.cur).is_some_and(|t| {
            t.frames
                .iter()
                .any(|f| matches!(f, Frame::Handle(m) if m.id == id))
        })
    }

    /// Returns true if `effect` is a standard effect: the runtime can serve
    /// it (`root_op`).
    pub(crate) fn is_std_effect(&self, effect: EffectId) -> bool {
        self.rt
            .prog
            .effects
            .get(effect.index())
            .is_some_and(|e| e.is_std)
    }

    /// The message of the fault of a perform of `op` of `effect` through a
    /// capability whose handler is not on the stack of the task
    /// ([`Self::handler_on_stack`]).
    pub(crate) fn dead_cap_message(&self, effect: EffectId, op: usize) -> String {
        let e = self.rt.prog.effects.get(effect.index());
        let ename = e.map_or("", |e| e.name.as_str());
        let opname = e
            .and_then(|e| e.ops.get(op))
            .map_or("", |o| o.name.as_str());
        format!(
            "a capability left its handler: the handler of `{ename}.{opname}` is not on this task"
        )
    }

    /// Returns true if a perform of `op` of `effect` with the lexical
    /// handlers `henv` goes to handler `id`, the handler of the capability of
    /// the perform (`docs/ir.md` 8.1). It is also true if the handler has no
    /// clause for `op` (the operation goes to an outer handler): then the
    /// machine finds a handler as for a perform through the row. A mark of
    /// `id` that is not on the stack of the task stops the run before this
    /// check ([`Self::handler_on_stack`]); here it gives true.
    pub(crate) fn finds_handler_of_cap(
        &self,
        effect: EffectId,
        op: usize,
        id: u64,
        henv: &HEnv,
    ) -> bool {
        let Some(frames) = self.tasks.get(self.cur).map(|t| &t.frames) else {
            return true;
        };
        let takes = frames.iter().any(
            |f| matches!(f, Frame::Handle(m) if m.id == id && m.clauses.iter().any(|c| c.0 == op)),
        );
        if !takes {
            return true;
        }
        match self.find_handler(effect, op, henv) {
            Some((idx, ..)) => matches!(frames.get(idx), Some(Frame::Handle(m)) if m.id == id),
            None => false,
        }
    }

    /// Performs `fail(msg)`.
    pub(crate) fn fail(&mut self, msg: String, henv: &HEnv) -> R<Flow> {
        let Some(e) = self.rt.b.fail else {
            let span = self.span_now();
            return Ok(self.abort_task(TaskResult::Failed {
                msg,
                kind: ErrorKind::Failed,
                span,
            }));
        };
        let op = self.rt.prog.effects[e]
            .ops
            .iter()
            .position(|o| o.name == "fail")
            .unwrap_or(0);
        self.perform(e, op, vec![Value::str(&msg)], henv)
    }

    /// Resumes a continuation with a value.
    pub(crate) fn resume(&mut self, k: ContId, args: Vec<Value>) -> R<Flow> {
        let v = args.into_iter().next().unwrap_or_default();
        // The fact oracle (plan stage R0z Z4): a clause frame resumes only the
        // continuation of its own activation. The `Resume` of a kont region
        // reads the continuation from the cell of a closure value, and the
        // facts take it as the continuation of the clause that runs it.
        if self.facts.is_some() {
            let frames = self.tasks.get(self.cur).map(|t| t.frames.as_slice());
            if let Some([.., Frame::Clause { cont }, Frame::Code(_)]) = frames {
                if *cont != k {
                    return Err(self.fault(
                        "fact oracle (kont region): a clause frame resumes a continuation that is not the continuation of its activation",
                    ));
                }
            }
            // A runtime resume node (plan stage R0z Z4b): the block of a call
            // of `sim.run` or `with_timeout` resumes, and the facts take it as
            // the continuation of the clause frame below the marker frame of
            // the call.
            if let Some(
                [.., Frame::Clause { cont }, Frame::Code(cf), Frame::Timeout { .. } | Frame::Sim { .. }, Frame::Code(_)],
            ) = frames
            {
                let at_node = self
                    .facts
                    .as_ref()
                    .is_some_and(|fo| fo.at_runtime_resume(cf.uid));
                // Strict in both ways: the record of the IR
                // (`Program::resume_runs`) and `resumes_at` of the facts at
                // the call must agree ([`runtime_check`]).
                let record = self
                    .facts
                    .as_ref()
                    .is_some_and(|fo| fo.runtime_record(cf.uid));
                if let Err(m) = runtime_check(record, at_node) {
                    return Err(self.fault(m));
                }
                if at_node && *cont != k {
                    return Err(self.fault(
                        "fact oracle (runtime resume): a block resumes a continuation that is not the continuation of the clause frame of its call",
                    ));
                }
            }
        }
        // A resume point in a handled body of a clause (plan stage R0z Z4
        // Part B): the frames from the frame of the handled body down to the
        // clause frame, with only the marks of the `handle`s between them.
        // The check is strict in both ways (review rounds 1 and 2): the
        // record of the IR (`Program::resume_handles`) and `resumes_at` of
        // the facts must agree ([`nested_check`]).
        let nested = self.facts.as_ref().and_then(|fo| {
            let frames = self.tasks.get(self.cur).map(|t| t.frames.as_slice())?;
            let Some(Frame::Code(top)) = frames.last() else {
                return None;
            };
            Some(nested_check(
                fo.nested_record(top.uid),
                fo.at_nested_resume(top.uid),
                nested_chain(frames.iter().map(below)),
            ))
        });
        let mut nested_uids: Option<Vec<u64>> = None;
        match nested {
            Some(Nested::Fail(m)) => return Err(self.fault(m)),
            Some(Nested::Check(cont, uids)) => {
                if cont != k {
                    return Err(self.fault(
                        "fact oracle (nested resume): a handled body of a clause resumes a continuation that is not the continuation of the clause frame below it",
                    ));
                }
                nested_uids = Some(uids);
            }
            Some(Nested::Skip) | None => {}
        }
        let Some(rec) = self.conts.get_mut(k) else {
            return Err(self.fault("internal: bad continuation"));
        };
        match rec.k.resume() {
            Ok(()) => {}
            Err(ContError::AlreadyResumed) => {
                return Err(self.fault("a `once` continuation was resumed twice"));
            }
            Err(ContError::AlreadyDropped) => {
                return Err(self.fault("a continuation was resumed after it was dropped"));
            }
        }
        // The fact oracle (issue #96): the continuation of the activation of
        // a clause frame is resumed now. From this event on, the clause frame
        // names its code with `Post` of its `handle`. If no clause frame owns
        // `k` on the stack of this task, nothing changes.
        if let Some(fo) = self.facts.as_mut() {
            let frames = self
                .tasks
                .get(self.cur)
                .map_or(&[][..], |t| t.frames.as_slice());
            if let Some(uid) = clause_owner(frames.iter().map(below), k) {
                fo.clause_resumed(uid);
            }
        }
        // A4 of the fact oracle: the clause frame waits at its `resume`
        // while the frames of the continuation run.
        if let (Some(fo), Some(Frame::Code(cf))) = (
            self.facts.as_mut(),
            self.tasks.get(self.cur).and_then(|t| t.frames.last()),
        ) {
            if crate::oracle::facts::tracked(cf.uid) {
                fo.check_wait_view(cf.uid, &cf.code, cf.pc);
                fo.wait_begin(cf.uid, &cf.code, &cf.slots, &self.heap, self.cur);
            }
        }
        // A4 of a copied clause frame (stage O95b): a copy of a clause frame
        // in a `multi` continuation waits at its `resume` too, by the view of
        // its IR location, with a fresh key. Its next op ends the wait.
        if let (Some(fo), Some(Frame::Code(cf))) = (
            self.facts.as_mut(),
            self.tasks
                .get_mut(self.cur)
                .and_then(|t| t.frames.last_mut()),
        ) {
            if cf.uid == 0 {
                cf.wait =
                    fo.copy_wait_begin(cf.wait, (&cf.code, cf.pc, &cf.slots), &self.heap, self.cur);
            }
        }
        // A4 at a runtime resume node (plan stage R0z Z4b): the clause frame
        // below the marker frame of the call waits while the rest runs.
        if let (
            Some(fo),
            Some([.., Frame::Code(cf), Frame::Timeout { .. } | Frame::Sim { .. }, Frame::Code(_)]),
        ) = (
            self.facts.as_mut(),
            self.tasks.get(self.cur).map(|t| t.frames.as_slice()),
        ) {
            if crate::oracle::facts::tracked(cf.uid) && fo.at_runtime_resume(cf.uid) {
                fo.runtime_wait_begin(cf.uid, &cf.code, &cf.slots, &self.heap, self.cur);
            }
        }
        // A4 at a resume point in a handled body of a clause (plan stage R0z
        // Z4 Part B): the frame of the handled body and each code frame below
        // it down to the clause frame wait while the rest runs.
        if let (Some(fo), Some(uids), Some(frames)) = (
            self.facts.as_mut(),
            &nested_uids,
            self.tasks.get(self.cur).map(|t| t.frames.as_slice()),
        ) {
            let codes: Vec<(u64, &crate::code::Code, &[Option<CellId>])> = frames
                .iter()
                .rev()
                .filter_map(|f| match f {
                    Frame::Code(cf) if uids.contains(&cf.uid) => {
                        Some((cf.uid, cf.code.as_ref(), cf.slots.as_slice()))
                    }
                    _ => None,
                })
                .collect();
            fo.nested_wait_begin(&codes, &self.heap, self.cur);
        }
        let Some(rec) = self.conts.get_mut(k) else {
            return Err(self.fault("internal: bad continuation"));
        };
        let frames = if rec.k.multi {
            let tmpl = std::mem::take(&mut rec.frames);
            let copy = self.copy_frames(&tmpl)?;
            self.conts[k].frames = tmpl;
            copy
        } else {
            std::mem::take(&mut rec.frames)
        };
        let back = self.task().frames.len();
        self.task().frames.extend(frames);
        let flow = self.deliver(v)?;
        // A `with_timeout` deadline that passed while the block was in the
        // continuation holds now: the block times out (ADR 0010). Only a
        // block that the resume puts back, at index `back` or above it.
        if let Some(f) = self.late_timeout_from(back) {
            return Ok(f);
        }
        Ok(flow)
    }

    /// Gives a value to the frame on top. Marks pass it down.
    pub(crate) fn deliver(&mut self, v: Value) -> R<Flow> {
        let cur = self.cur;
        loop {
            let Some(top) = self.tasks[cur].frames.last_mut() else {
                return self.end_task(v);
            };
            match top {
                Frame::Code(cf) => {
                    cf.stack.push(v);
                    return Ok(Flow::Continue);
                }
                Frame::Unwind(_) => {
                    // The result of an `on abort` function.
                    self.heap.drop_value(v);
                    return Ok(Flow::Continue);
                }
                Frame::Handle(_) | Frame::Scope { .. } => {
                    self.tasks[cur].frames.pop();
                }
                Frame::Timeout { id, .. } => {
                    let id = *id;
                    self.tasks[cur].frames.pop();
                    self.remove_timeout(id);
                }
                Frame::Sim { outer, .. } => {
                    let outer = *outer;
                    self.tasks[cur].frames.pop();
                    self.tasks[cur].sim_worker = outer;
                    self.trace.push(TraceEvent::SimEnd);
                }
                Frame::Clause { cont } => {
                    let k = *cont;
                    self.tasks[cur].frames.pop();
                    let frames = std::mem::take(&mut self.conts[k].frames);
                    if self.conts[k].k.drop_now() {
                        // The clause returned without a resume: abort the computation.
                        self.tasks[cur].frames.push(Frame::Unwind(Box::new(Unwind {
                            frames,
                            aborts: VecDeque::new(),
                            then: After::Deliver(v),
                            prepass: false,
                            children: Vec::new(),
                        })));
                        return Ok(Flow::Continue);
                    }
                    // The clause ends: a closure that it gave away cannot
                    // resume the continuation later.
                    self.conts[k].k.end();
                    self.drop_frames(frames);
                }
                Frame::Fork { .. } => {
                    return Err(self.fault("internal: a value reached a fork mark"));
                }
            }
        }
    }

    /// Ends the current task with the value `v`. If the unwinder already
    /// finished the handle of the task (its `on abort` cancelled the task),
    /// no `join` can take the value. Then the task finishes the live linear
    /// parts of the value itself before it ends (ADR 0010).
    fn end_task(&mut self, v: Value) -> R<Flow> {
        let cur = self.cur;
        if self.tasks[cur].handle.state != LinState::Aborted {
            self.finish_task(cur, TaskResult::Ok(v));
            return Ok(Flow::Done);
        }
        let mut found = Vec::new();
        let rest = self.extract_linear(v, &mut found);
        let mut live = VecDeque::new();
        for x in found {
            if self.unwind_lin(&x)? {
                live.push_back(x);
            } else {
                self.heap.drop_value(x);
            }
        }
        if live.is_empty() {
            self.finish_task(cur, TaskResult::Ok(rest));
            return Ok(Flow::Done);
        }
        self.tasks[cur].frames.push(Frame::Unwind(Box::new(Unwind {
            frames: Vec::new(),
            aborts: live,
            then: After::Finish(TaskResult::Ok(rest)),
            prepass: true,
            children: Vec::new(),
        })));
        Ok(Flow::Continue)
    }

    /// Starts a simulation with `workers` simulated workers: it replaces the
    /// root handlers for the code above its `Sim` frame and for the tasks that
    /// this code spawns.
    pub(crate) fn enter_sim(&mut self, seed: u64, workers: usize) -> SimId {
        self.sims.push(super::SimState {
            start: self.now,
            partition: None,
            sched: crate::rng::Rng::new(seed),
            rand: crate::rng::Rng::new(seed ^ super::RAND_SALT),
            queues: (0..workers.max(1)).map(|_| VecDeque::new()).collect(),
        });
        self.trace.push(TraceEvent::SimStart { seed });
        self.sims.len() - 1
    }

    /// Aborts the whole current task: unwinds every frame, then ends the task.
    pub(crate) fn abort_task(&mut self, result: TaskResult) -> Flow {
        let cur = self.cur;
        let frames = std::mem::take(&mut self.tasks[cur].frames);
        self.tasks[cur].frames.push(Frame::Unwind(Box::new(Unwind {
            frames,
            aborts: VecDeque::new(),
            then: After::Finish(result),
            prepass: false,
            children: Vec::new(),
        })));
        Flow::Continue
    }

    /// Aborts the block of a `with_timeout` whose deadline passed: the timeout mark at
    /// index `idx` of the frames of the current task.
    pub(crate) fn timeout_unwind(&mut self, idx: usize) -> Option<Flow> {
        let cur = self.cur;
        let henv = match self.tasks[cur].frames.get(idx)? {
            Frame::Timeout { henv, .. } => henv.clone(),
            _ => return None,
        };
        let frames = self.tasks[cur].frames.split_off(idx);
        self.trace.push(TraceEvent::Timeout { task: cur });
        self.tasks[cur].frames.push(Frame::Unwind(Box::new(Unwind {
            frames,
            aborts: VecDeque::new(),
            then: After::Fail {
                msg: "timeout".into(),
                henv,
            },
            prepass: false,
            children: Vec::new(),
        })));
        Some(Flow::Continue)
    }

    /// A child of scope `sid` failed. Unwinds the frames of the scope, which
    /// cancels the other children, and then performs `fail(msg)` with the
    /// handlers of the scope, as `timeout_unwind` does for a `with_timeout`
    /// block. Handlers are lexical: a handler that the owner installed inside
    /// the scope does not get the failure (ADR 0010). `check_interrupt` calls
    /// this only while the frame of the scope is on the task stack.
    pub(crate) fn scope_fail_unwind(&mut self, sid: crate::value::ScopeId) -> Option<Flow> {
        let cur = self.cur;
        let idx = Self::scope_frame(&self.tasks[cur].frames, sid)?;
        let s = self.scopes.get_mut(sid)?;
        let msg = s.failure.clone()?;
        s.propagated = true;
        let henv = s.henv.clone();
        let frames = self.tasks[cur].frames.split_off(idx);
        self.tasks[cur].frames.push(Frame::Unwind(Box::new(Unwind {
            frames,
            aborts: VecDeque::new(),
            then: After::Fail { msg, henv },
            prepass: false,
            children: Vec::new(),
        })));
        Some(Flow::Continue)
    }

    /// Returns the tasks of every scope in a set of frames.
    fn children_in(&self, frames: &[Frame], out: &mut Vec<TaskId>) {
        for f in frames {
            match f {
                Frame::Scope { scope } | Frame::Fork { scope, .. } => {
                    if let Some(s) = self.scopes.get(*scope) {
                        out.extend(s.children.iter().copied());
                    }
                }
                Frame::Clause { cont } => {
                    if let Some(c) = self.conts.get(*cont) {
                        self.children_in(&c.frames, out);
                    }
                }
                Frame::Unwind(u) => self.children_in(&u.frames, out),
                _ => {}
            }
        }
    }

    fn unwind_top(&mut self) -> R<&mut Unwind> {
        let cur = self.cur;
        match self.tasks[cur].frames.last_mut() {
            Some(Frame::Unwind(u)) => Ok(u),
            _ => Err(crate::error::RuntimeError::new(
                ErrorKind::Fault,
                "internal: no unwinding",
                None,
            )),
        }
    }

    /// One step of an unwinding.
    pub(crate) fn unwind_step(&mut self) -> R<Flow> {
        let u = self.unwind_top()?;
        if !u.prepass {
            u.prepass = true;
            let frames = std::mem::take(&mut u.frames);
            let mut kids = Vec::new();
            self.children_in(&frames, &mut kids);
            for &k in &kids {
                if self.is_done(k) {
                    self.oracle_join(k);
                }
            }
            kids.retain(|&t| !self.is_done(t));
            for &t in &kids {
                self.cancel(t);
            }
            let u = self.unwind_top()?;
            u.frames = frames;
            u.children = kids;
        }
        let kids = self.unwind_top()?.children.clone();
        let pending: Vec<TaskId> = kids.iter().copied().filter(|&t| !self.is_done(t)).collect();
        if !pending.is_empty() {
            return Ok(self.block(Wait::Children(pending), SuspendReason::Children));
        }
        for k in kids {
            self.oracle_join(k);
        }
        let u = self.unwind_top()?;
        if let Some(v) = u.aborts.pop_front() {
            return self.run_on_abort(v);
        }
        if let Some(f) = u.frames.pop() {
            return self.unwind_frame(f);
        }
        let cur = self.cur;
        let Some(Frame::Unwind(u)) = self.tasks[cur].frames.pop() else {
            return Err(self.fault("internal: no unwinding"));
        };
        let flow = match u.then {
            After::Deliver(v) => self.deliver(v)?,
            After::Finish(r) => {
                self.finish_task(cur, r);
                return Ok(Flow::Done);
            }
            After::Fail { msg, henv } => self.fail(msg, &henv)?,
        };
        // The unwinding deferred the interrupts of the task for the frames
        // below it (`defers`, `live_base`): a cancel, a deadline that passed,
        // a failure of a child. The task handles them now (ADR 0010).
        if flow == Flow::Done {
            return Ok(flow);
        }
        if let Some(f) = self.check_interrupt() {
            return Ok(f);
        }
        Ok(flow)
    }

    /// Unwinds one frame: finds live linear values and drops the rest. A
    /// frame of the IR compiler at an op with a landing pad runs its cleanup
    /// chain (`enter_pad`).
    fn unwind_frame(&mut self, f: Frame) -> R<Flow> {
        match f {
            Frame::Code(cf) => {
                let Some(cf) = self.enter_pad(cf)? else {
                    return Ok(Flow::Continue);
                };
                let mut found = Vec::new();
                for v in self.frame_values(cf) {
                    let rest = self.extract_linear(v, &mut found);
                    self.heap.drop_value(rest);
                }
                let mut live = Vec::new();
                for v in found {
                    if self.unwind_lin(&v)? {
                        live.push(v);
                    } else {
                        self.heap.drop_value(v);
                    }
                }
                self.unwind_top()?.aborts.extend(live);
            }
            Frame::Clause { cont } => {
                let frames = std::mem::take(&mut self.conts[cont].frames);
                if self.conts[cont].k.drop_now() {
                    self.unwind_top()?.frames.extend(frames);
                } else {
                    self.conts[cont].k.end();
                    self.drop_frames(frames);
                }
            }
            Frame::Scope { scope } | Frame::Fork { scope, .. } => {
                let all: Vec<TaskId> = self
                    .scopes
                    .get(scope)
                    .map(|s| s.children.clone())
                    .unwrap_or_default();
                for &k in &all {
                    if self.is_done(k) {
                        self.oracle_join(k);
                    }
                }
                let kids: Vec<TaskId> = all.iter().copied().filter(|&t| !self.is_done(t)).collect();
                if !kids.is_empty() {
                    for &t in &kids {
                        self.cancel(t);
                    }
                    let u = self.unwind_top()?;
                    u.frames.push(f);
                    u.children.clone_from(&kids);
                    return Ok(self.block(Wait::Children(kids), SuspendReason::Children));
                }
                // The results of the children that are done and that no
                // `join` can take: the value of a fork branch, and the result
                // of a task whose handle went to the scope (`done_results`).
                let live = self.done_results(&all)?;
                self.unwind_top()?.aborts.extend(live);
            }
            Frame::Timeout { id, .. } => self.remove_timeout(id),
            Frame::Sim { outer, .. } => {
                let cur = self.cur;
                self.tasks[cur].sim_worker = outer;
                self.trace.push(TraceEvent::SimEnd);
            }
            Frame::Handle(_) => {}
            Frame::Unwind(inner) => {
                let inner = *inner;
                // The value that the inner unwinding gives at its end, such as
                // the value of a clause that did not resume, goes away: the
                // unwinder finishes its linear parts.
                let mut found = Vec::new();
                match inner.then {
                    After::Deliver(v) | After::Finish(TaskResult::Ok(v)) => {
                        let rest = self.extract_linear(v, &mut found);
                        self.heap.drop_value(rest);
                    }
                    After::Finish(_) | After::Fail { .. } => {}
                }
                let mut live = Vec::new();
                for v in found {
                    if self.unwind_lin(&v)? {
                        live.push(v);
                    } else {
                        self.heap.drop_value(v);
                    }
                }
                let u = self.unwind_top()?;
                u.frames.extend(inner.frames);
                u.aborts.extend(inner.aborts);
                u.aborts.extend(live);
            }
        }
        Ok(Flow::Continue)
    }

    /// Returns the values of a code frame, innermost first: the operand stack from
    /// the top, then temporaries, then slots in reverse order, then the captures
    /// that the frame owns (the first frame of a task).
    ///
    /// A closure is a copy value, so it stays in its cell. A closure that owns
    /// cells is in the result too: the unwinder finishes the linear values in
    /// its cells (`extract_linear`).
    fn frame_values(&mut self, cf: CodeFrame) -> Vec<Value> {
        let mut vals: Vec<Value> = cf.stack.into_iter().rev().collect();
        let mut cells: Vec<CellId> = cf.temps.into_iter().rev().collect();
        // A slot of a temporary cell is on the temporary list too.
        let n = cf.code.local_slots();
        cells.extend(cf.slots.into_iter().take(n).rev().flatten());
        cells.extend(cf.owned.into_iter().rev());
        self.cell_values(cells, &mut vals);
        vals
    }

    /// Ends the scope of each cell, as at a normal end (`end_cells`), so the
    /// oracle sees a later read through a reference into the cell. Puts the
    /// value of each cell that is not a copy value into `vals`, and each
    /// closure that owns cells.
    fn cell_values(&mut self, cells: Vec<CellId>, vals: &mut Vec<Value>) {
        for c in cells {
            if let Some(v) = self.heap.end_cell_value(c) {
                vals.push(v);
            } else if let Ok(s) = self.heap.slot(c) {
                owning_closures(&s.val, vals);
            }
        }
    }

    /// Starts the cleanup chain of a frame that unwinds (`docs/ir.md` 8.2).
    /// The op that aborted the frame is the op before `pc` (a call that has
    /// a frame above it), or the op at `pc` (a wait that runs again when the
    /// task wakes). If that op has a landing pad, the frame goes back on top
    /// of the task stack in unwind mode, at the first op of its chain, and
    /// keeps the list of its cells for the scan at `UnwindExit`. Else, and
    /// for a frame that is in unwind mode already, the frame comes back.
    ///
    /// A value on the operand stack is the result of the aborting op on its
    /// way to its destination: a handler gave it, and an interrupt that the
    /// unwinding deferred aborts the frame before the store. It is in no
    /// cell of the chain, so the unwinder finishes it first.
    fn enter_pad(&mut self, mut cf: CodeFrame) -> R<Option<CodeFrame>> {
        if cf.chain.is_some() {
            return Ok(Some(cf));
        }
        let pad = cf
            .pc
            .checked_sub(1)
            .and_then(|at| cf.code.pad(at))
            .or_else(|| cf.code.pad(cf.pc));
        let Some(pad) = pad else {
            return Ok(Some(cf));
        };
        if crate::oracle::facts::tracked(cf.uid) && self.facts.is_some() {
            let live = self.holds_live_linear(&cf);
            if let Some(Err(m)) = self.facts.as_mut().map(|f| f.check_abort(cf.uid, live)) {
                return Err(self.fault(m));
            }
        }
        let n = cf.code.local_slots();
        let mut cells = cf.temps.clone();
        cells.extend(cf.slots.iter().take(n).flatten().copied());
        cf.chain = Some(cells);
        cf.pc = pad;
        let stack = std::mem::take(&mut cf.stack);
        self.task().frames.push(Frame::Code(cf));
        let mut found = Vec::new();
        for v in stack.into_iter().rev() {
            let rest = self.extract_linear(v, &mut found);
            self.heap.drop_value(rest);
        }
        let live = self.abort_found(found)?;
        self.inner_unwind(Vec::new(), live);
        Ok(None)
    }

    /// True if a cell of code frame `cf` holds a live linear value (the
    /// check D4 of the fact oracle).
    fn holds_live_linear(&self, cf: &CodeFrame) -> bool {
        let n = cf.code.local_slots();
        let cells = cf.temps.iter().chain(cf.slots.iter().take(n).flatten());
        let mut work: Vec<&Value> = cells
            .filter_map(|&c| self.heap.slot(c).ok().map(|s| &s.val))
            .collect();
        let mut budget = 100_000usize;
        while let Some(v) = work.pop() {
            budget = budget.saturating_sub(1);
            if budget == 0 {
                return false;
            }
            match v {
                Value::Struct(o) => {
                    let live = o.lin.is_some_and(|id| {
                        self.lins
                            .get(id)
                            .is_some_and(|l| l.l.state == LinState::Live)
                    });
                    if live {
                        return true;
                    }
                    work.extend(o.fields.iter());
                }
                Value::Task(t) => {
                    if self
                        .tasks
                        .get(*t)
                        .is_some_and(|x| x.handle.state == LinState::Live)
                    {
                        return true;
                    }
                }
                Value::Enum(e) => work.extend(e.fields.iter()),
                Value::Tuple(vs) | Value::List(vs) => work.extend(vs.iter()),
                Value::Vec(c) | Value::Boxed(c) => {
                    if let Ok(s) = self.heap.slot(*c) {
                        work.push(&s.val);
                    }
                }
                _ => {}
            }
        }
        false
    }

    /// Marks each live linear value in `found` as aborted. Returns the
    /// values whose `on abort` must run; drops the others.
    fn abort_found(&mut self, found: Vec<Value>) -> R<VecDeque<Value>> {
        let mut live = VecDeque::new();
        for v in found {
            if self.unwind_lin(&v)? {
                live.push_back(v);
            } else {
                self.heap.drop_value(v);
            }
        }
        Ok(live)
    }

    /// Unwinds `frames` and runs the `on abort` of `aborts` in an inner
    /// unwinding above the frame in unwind mode. When it ends, it gives `()`
    /// to that frame, and its cleanup chain goes on. If there is nothing to
    /// do, nothing happens.
    fn inner_unwind(&mut self, frames: Vec<Frame>, aborts: VecDeque<Value>) {
        if frames.is_empty() && aborts.is_empty() {
            return;
        }
        // The children of the scopes in `frames` are in the prepass of the
        // outer unwinding too. A second prepass finds them done or cancels
        // them again: both do nothing new.
        let prepass = frames.is_empty();
        self.task().frames.push(Frame::Unwind(Box::new(Unwind {
            frames,
            aborts,
            then: After::Deliver(Value::Unit),
            prepass,
            children: Vec::new(),
        })));
    }

    /// `UnwindValue`: takes the live linear values out of the value at the
    /// place, and runs their `on abort` in an inner unwinding above the
    /// frame. The chain goes on when the inner unwinding ends. A place that
    /// names no value does nothing.
    pub(crate) fn unwind_value(&mut self, var: VarRef, path: &[UnwindStep]) -> R<Flow> {
        let fr = self.fr()?;
        let cell = match var {
            VarRef::Local(s) => fr.slots.get(s as usize).copied().flatten(),
            VarRef::Cap(i) => fr.caps.get(i as usize).copied(),
        };
        let Some((cell, at)) = cell.and_then(|c| self.unwind_place(c, path)) else {
            return Ok(Flow::Continue);
        };
        let Some(v) = self
            .heap
            .slot_mut(cell)
            .ok()
            .and_then(|s| value_mut(&mut s.val, &at))
        else {
            return Ok(Flow::Continue);
        };
        let v = take_moved(v);
        let mut found = Vec::new();
        let rest = self.extract_linear(v, &mut found);
        if let Some(x) = self
            .heap
            .slot_mut(cell)
            .ok()
            .and_then(|s| value_mut(&mut s.val, &at))
        {
            *x = rest;
        }
        let live = self.abort_found(found)?;
        self.inner_unwind(Vec::new(), live);
        Ok(Flow::Continue)
    }

    /// Returns the cell and the path in the cell of an unwind place, or
    /// `None` if the place names no value: a step into another variant, or
    /// a `Deref` of a value that is not a `Box`. `Elems` names the whole
    /// buffer: `extract_linear` finishes each element.
    fn unwind_place(&self, cell: CellId, path: &[UnwindStep]) -> Option<(CellId, Vec<u32>)> {
        let mut cell = cell;
        let mut at: Vec<u32> = Vec::new();
        for step in path {
            match *step {
                UnwindStep::Part(i) => at.push(i),
                UnwindStep::Variant(v) => {
                    let val = value_at(&self.heap.slot(cell).ok()?.val, &at)?;
                    if !matches!(val, Value::Enum(e) if e.variant == v) {
                        return None;
                    }
                }
                UnwindStep::Deref => {
                    let val = value_at(&self.heap.slot(cell).ok()?.val, &at)?;
                    let Value::Boxed(c) = val else {
                        return None;
                    };
                    cell = *c;
                    at.clear();
                }
                UnwindStep::Elems => break,
            }
        }
        Some((cell, at))
    }

    /// `UnwindKont`: aborts the continuation in the slot if it is fresh. Its
    /// frames unwind in an inner unwinding above the frame, before the next
    /// op of the chain (the order of the effects model, `docs/ir.md` 5.1.6).
    /// The `Clause` mark below the frame then finds the continuation dropped.
    pub(crate) fn unwind_kont(&mut self, slot: u32) -> R<Flow> {
        let fr = self.fr()?;
        let Some(c) = fr.slots.get(slot as usize).copied().flatten() else {
            return Ok(Flow::Continue);
        };
        let Some(Value::Cont(k)) = self.heap.slot(c).ok().map(|s| &s.val) else {
            return Ok(Flow::Continue);
        };
        let k = *k;
        let Some(rec) = self.conts.get_mut(k) else {
            return Ok(Flow::Continue);
        };
        if !rec.k.drop_now() {
            return Ok(Flow::Continue);
        }
        let frames = std::mem::take(&mut rec.frames);
        self.inner_unwind(frames, VecDeque::new());
        Ok(Flow::Continue)
    }

    /// `UnwindExit`: the frame leaves the unwinding. The scan of its cells
    /// stays as a check (`docs/ir.md` 8.2): a live linear value in a cell
    /// that the chain did not end, or in a closure in a cell that it ended,
    /// is an error of the chain. The oracle reports it; the unwinder
    /// finishes the value as before. The captures that the first frame of a
    /// task owns are not in the chain: the unwinder finishes them here.
    pub(crate) fn unwind_exit(&mut self) -> R<Flow> {
        let cur = self.cur;
        let Some(Frame::Code(mut cf)) = self.tasks[cur].frames.pop() else {
            return Err(self.fault("internal: no frame in unwind mode"));
        };
        let chain = cf.chain.take().unwrap_or_default();
        let owned = std::mem::take(&mut cf.owned);
        let name = cf.code.name.clone();
        let mut vals = self.frame_values(cf);
        for c in chain {
            if let Ok(s) = self.heap.slot(c) {
                owning_closures(&s.val, &mut vals);
            }
        }
        let mut found = Vec::new();
        for v in vals {
            let rest = self.extract_linear(v, &mut found);
            self.heap.drop_value(rest);
        }
        if !found.is_empty() {
            if let Some(o) = self.heap.oracle() {
                o.borrow_mut().left_after_chain(&name);
            }
        }
        let mut vals = Vec::new();
        self.cell_values(owned, &mut vals);
        for v in vals {
            let rest = self.extract_linear(v, &mut found);
            self.heap.drop_value(rest);
        }
        let live = self.abort_found(found)?;
        self.unwind_top()?.aborts.extend(live);
        Ok(Flow::Continue)
    }

    /// Drops the frames of a continuation that will not run.
    pub(crate) fn drop_frames(&mut self, frames: Vec<Frame>) {
        for f in frames.into_iter().rev() {
            match f {
                Frame::Code(cf) => self.cleanup_frame(cf),
                Frame::Clause { cont } => {
                    let fs = std::mem::take(&mut self.conts[cont].frames);
                    let _ = self.conts[cont].k.drop_now();
                    self.conts[cont].k.end();
                    self.drop_frames(fs);
                }
                Frame::Timeout { id, .. } => self.remove_timeout(id),
                Frame::Unwind(u) => self.drop_frames(u.frames),
                _ => {}
            }
        }
    }

    /// Takes the live linear values out of a value.
    fn extract_linear(&mut self, v: Value, out: &mut Vec<Value>) -> Value {
        match v {
            Value::Struct(o)
                if o.lin.is_some_and(|id| {
                    self.lins
                        .get(id)
                        .is_some_and(|l| l.l.state == LinState::Live)
                }) =>
            {
                out.push(Value::Struct(o));
                Value::Moved
            }
            Value::Task(t)
                if self
                    .tasks
                    .get(t)
                    .is_some_and(|x| x.handle.state == LinState::Live) =>
            {
                out.push(Value::Task(t));
                Value::Moved
            }
            Value::Struct(mut o) => {
                let fields = std::mem::take(&mut o.fields);
                o.fields = fields
                    .into_iter()
                    .map(|f| self.extract_linear(f, out))
                    .collect();
                Value::Struct(o)
            }
            Value::Enum(mut e) => {
                let fields = std::mem::take(&mut e.fields);
                e.fields = fields
                    .into_iter()
                    .map(|f| self.extract_linear(f, out))
                    .collect();
                Value::Enum(e)
            }
            Value::Tuple(vs) => Value::Tuple(
                vs.into_iter()
                    .map(|f| self.extract_linear(f, out))
                    .collect(),
            ),
            Value::List(vs) => Value::List(
                vs.into_iter()
                    .map(|f| self.extract_linear(f, out))
                    .collect(),
            ),
            Value::Vec(c) | Value::Boxed(c) => {
                let owned = self
                    .heap
                    .slot(c)
                    .is_ok_and(|s| matches!(s.kind, SlotKind::Buf | SlotKind::Boxed));
                if owned {
                    if let Ok(inner) = self.heap.take(&Place::root(c)) {
                        let rest = self.extract_linear(inner, out);
                        if let Ok(s) = self.heap.slot_mut(c) {
                            s.val = rest;
                        }
                    }
                }
                v
            }
            // A closure holds the captures that it moved in cells of its own.
            Value::Closure(c) => {
                for &cell in &c.owned {
                    let inner = match self.heap.slot_mut(cell) {
                        Ok(s) => take_moved(&mut s.val),
                        Err(_) => continue,
                    };
                    let rest = self.extract_linear(inner, out);
                    if let Ok(s) = self.heap.slot_mut(cell) {
                        s.val = rest;
                    }
                }
                Value::Closure(c)
            }
            other => other,
        }
    }

    /// Marks a linear value as aborted. Returns true if `on abort` must run.
    /// A live value whose type has no `on abort` is a fault: the checker
    /// rejects it (W0602), and the unwinder cannot finish it.
    fn unwind_lin(&mut self, v: &Value) -> R<bool> {
        let r = match v {
            Value::Struct(o) => o
                .lin
                .and_then(|id| self.lins.get_mut(id))
                .map_or(Ok(false), |l| l.l.unwind()),
            Value::Task(t) => self
                .tasks
                .get_mut(*t)
                .map_or(Ok(false), |x| x.handle.unwind()),
            _ => Ok(false),
        };
        r.map_err(|_| {
            let ty = match v {
                Value::Struct(o) => self.rt.adts.get(o.adt.index()).map_or("?", |a| &*a.name),
                _ => "Task",
            };
            self.fault(format!(
                "a linear value of type `{ty}` has no `on abort`, so the unwinder cannot finish it"
            ))
        })
    }

    /// Runs `on abort` for one linear value. The record of the value is
    /// finished (`Aborted`), so the `on abort` function gets the value
    /// without its record.
    fn run_on_abort(&mut self, v: Value) -> R<Flow> {
        let cur = self.cur;
        match v {
            Value::Struct(mut o) => {
                o.lin = None;
                let info = &self.rt.adts[o.adt.index()];
                let ty = info.name.to_string();
                let f = info.on_abort;
                let code =
                    f.and_then(|f| self.rt.compiled.fn_code.get(f.index()).copied().flatten());
                let Some(code) = code else {
                    self.heap.drop_value(Value::Struct(o));
                    return Ok(Flow::Continue);
                };
                self.trace.push(TraceEvent::OnAbort { task: cur, ty });
                let f = self.code_frame(
                    code,
                    vec![Value::Struct(o)],
                    Rc::from(Vec::new()),
                    HEnv::default(),
                )?;
                self.task().frames.push(Frame::Code(f));
            }
            Value::Task(t) => {
                self.trace.push(TraceEvent::OnAbort {
                    task: cur,
                    ty: "Task".into(),
                });
                // A cancel does not finish the result of a task that is done:
                // the unwinder finishes its linear parts now. A task that is
                // not done finishes them itself when it ends (`end_task`).
                if self.is_done(t) {
                    let live = self.done_results(&[t])?;
                    self.unwind_top()?.aborts.extend(live);
                } else {
                    self.cancel(t);
                }
            }
            other => self.heap.drop_value(other),
        }
        Ok(Flow::Continue)
    }

    /// Performs `fail(msg)` with the handlers `henv` after the unwinder
    /// finishes the live linear parts of the results of `tasks` that are done:
    /// a `fork` with a failed branch does not give the values of the others.
    pub(crate) fn fail_after_results(
        &mut self,
        tasks: &[TaskId],
        msg: String,
        henv: HEnv,
    ) -> R<Flow> {
        let cur = self.cur;
        self.tasks[cur].frames.push(Frame::Unwind(Box::new(Unwind {
            frames: Vec::new(),
            aborts: VecDeque::new(),
            then: After::Fail { msg, henv },
            prepass: true,
            children: Vec::new(),
        })));
        let live = self.done_results(tasks)?;
        self.unwind_top()?.aborts.extend(live);
        Ok(Flow::Continue)
    }

    /// Takes the results of the tasks `tasks` that are done and that no
    /// `join` took, and returns their live linear parts, each marked as
    /// aborted (`unwind_lin`). The other parts are dropped. The unwinder runs
    /// `on abort` for the returned values.
    ///
    /// A handle that is live and that a value still holds keeps the result:
    /// the handle can leave the frames that unwind, for example in the value
    /// of a clause that does not resume. Its owner takes the result with a
    /// `join`, or the `on abort` of the handle finishes it (`run_on_abort`).
    /// So this takes only the result of a task whose handle was dropped, used
    /// or finished: a branch of a `fork`, a task whose handle went to the
    /// scope, a detached task, or a task whose handle the unwinder finished.
    fn done_results(&mut self, tasks: &[TaskId]) -> R<Vec<Value>> {
        let mut found = Vec::new();
        for &t in tasks {
            let ok = matches!(
                self.tasks.get(t).and_then(|x| x.result.as_ref()),
                Some(TaskResult::Ok(_))
            );
            let held = self
                .tasks
                .get(t)
                .is_some_and(|x| x.handle.state == LinState::Live)
                && !self.heap.handle_dropped(t);
            if !ok || held {
                continue;
            }
            if let Some(TaskResult::Ok(v)) = self.tasks[t].result.take() {
                let rest = self.extract_linear(v, &mut found);
                self.heap.drop_value(rest);
            }
        }
        let mut live = Vec::new();
        for v in found {
            if self.unwind_lin(&v)? {
                live.push(v);
            } else {
                self.heap.drop_value(v);
            }
        }
        Ok(live)
    }

    /// Copies the frames of a `multi` continuation. Cells that the frames own get
    /// fresh copies, so each resume starts from the captured state. A clause
    /// frame in them gets a copy of its continuation, with a copy of its frames:
    /// each copy resumes or drops its own continuation. The clauses of a handler
    /// mark in them capture the copied cells. The fact oracle checks the
    /// state of the references of the copied frames at the copy (A4 of
    /// re-entries, stage R0k-c2).
    ///
    /// The frames also own the capture cells of the closure values of the IR
    /// engine that they reach ([`SlotKind::Capture`], issue #94): the cells
    /// of each closure value in an owned cell or on an operand stack
    /// ([`crate::heap::Heap::owned_cells`]), and the capture cells that a
    /// frame or a handler mark names (a frame that runs the closure body, and
    /// a handled body, a clause or a scope body in it). So the reference of a
    /// `ByRef` capture points into the copy, and the continuation of a `Kont`
    /// capture is the record of the copy.
    ///
    /// The copies share each other cell: a local of the site, an `Rc` object,
    /// the cell of a capture that a closure moved, and a kept cell that no
    /// copied frame owns (the cell of a local or a parameter of a frame that
    /// ended), with the closure values in them.
    fn copy_frames(&mut self, frames: &[Frame]) -> R<Vec<Frame>> {
        // The continuations of the clause frames, also inside those continuations.
        let mut nested: Vec<(ContId, Vec<Frame>)> = Vec::new();
        let mut work = clause_conts(frames);
        while let Some(k) = work.pop() {
            if nested.iter().any(|(j, _)| *j == k) {
                continue;
            }
            let fs = self
                .conts
                .get(k)
                .map(|c| c.frames.clone())
                .unwrap_or_default();
            work.extend(clause_conts(&fs));
            nested.push((k, fs));
        }
        let lists: Vec<&[Frame]> = std::iter::once(frames)
            .chain(nested.iter().map(|(_, fs)| fs.as_slice()))
            .collect();
        let mut owned: Vec<CellId> = Vec::new();
        for f in lists.iter().copied().flatten() {
            match f {
                Frame::Code(cf) => {
                    owned.extend(cf.slots.iter().flatten().copied());
                    owned.extend(cf.temps.iter().copied());
                    owned.extend(cf.owned.iter().copied());
                    // The capture cells of the closure that the frame runs
                    // (or of the closure around its handled body, clause or
                    // scope body). It is possible that no cell holds the
                    // closure value: a call can move it into the frame.
                    let caps = cf.caps.iter().copied();
                    owned.extend(caps.filter(|c| self.heap.is_capture(*c)));
                }
                Frame::Handle(h) => {
                    for (_, _, cells) in h.clauses.iter() {
                        let cells = cells.iter().copied();
                        owned.extend(cells.filter(|c| self.heap.is_capture(*c)));
                    }
                }
                _ => {}
            }
        }
        let mut extra = Vec::new();
        for &c in &owned {
            if let Ok(s) = self.heap.slot(c) {
                self.heap.owned_cells(&s.val, &mut extra);
            }
        }
        for f in lists.iter().copied().flatten() {
            if let Frame::Code(cf) = f {
                for v in &cf.stack {
                    self.heap.owned_cells(v, &mut extra);
                }
            }
        }
        owned.extend(extra);
        // The mutation of the tests (plan stage R0z Z4C-a): no copy of the
        // capture cells (as before the fix of issue #94).
        if self.opts.no_capture_copies {
            owned.retain(|c| !self.heap.is_capture(*c));
        }
        // Each nested continuation gets a record of its own, in the same state
        // (`Continuation::fork_multi`, the copy step of the effects model:
        // `fork_linked` in `proofs/link`). The checker lets no copy resume a
        // fresh `once` continuation (the multi rule, E5): it is dead there.
        let mut kmap: BTreeMap<ContId, ContId> = BTreeMap::new();
        for (k, _) in &nested {
            let Some(fork) = self.conts.get(*k).map(|c| c.k.fork_multi()) else {
                continue;
            };
            kmap.insert(*k, self.conts.len());
            self.conts.push(ContRec {
                k: fork,
                frames: Vec::new(),
            });
        }
        let mut map: BTreeMap<CellId, CellId> = BTreeMap::new();
        for c in owned {
            if map.contains_key(&c) {
                continue;
            }
            let kind = self.heap.slot(c).map_or(SlotKind::Local, |s| s.kind);
            let n = self.heap.alloc(kind, Value::Moved);
            map.insert(c, n);
        }
        // A4 of re-entries: each frame that the oracle follows goes on from
        // its node in the copy.
        if let Some(fo) = self.facts.as_mut() {
            let mut bodies: Vec<u32> = Vec::new();
            let mut uids: Vec<u64> = Vec::new();
            for f in lists.iter().copied().flatten() {
                if let Frame::Code(cf) = f {
                    bodies.extend(cf.code.locs.iter().map(|l| l.body));
                    if crate::oracle::facts::tracked(cf.uid) {
                        uids.push(cf.uid);
                    }
                }
            }
            bodies.sort_unstable();
            bodies.dedup();
            let mut failed = None;
            for u in uids {
                if let Err(m) = fo.reentry_copy(u, &map, &bodies) {
                    failed = Some(m);
                    break;
                }
            }
            if let Some(m) = failed {
                return Err(self.fault(m));
            }
        }
        let pairs: Vec<(CellId, CellId)> = map.iter().map(|(a, b)| (*a, *b)).collect();
        for (old, new) in pairs {
            let v = self
                .heap
                .slot(old)
                .map(|s| s.val.clone())
                .unwrap_or_default();
            let nv = remap_conts(self.heap.remap(&v, &map), &kmap);
            if let Ok(s) = self.heap.slot_mut(new) {
                s.val = nv;
            }
        }
        for (k, fs) in &nested {
            let copy = self.copy_list(fs, &map, &kmap);
            if let Some(rec) = kmap.get(k).and_then(|&n| self.conts.get_mut(n)) {
                rec.frames = copy;
            }
        }
        Ok(self.copy_list(frames, &map, &kmap))
    }

    /// Copies a list of frames with the cell map `map` and the continuation map
    /// `kmap` of `copy_frames`.
    fn copy_list(
        &mut self,
        frames: &[Frame],
        map: &BTreeMap<CellId, CellId>,
        kmap: &BTreeMap<ContId, ContId>,
    ) -> Vec<Frame> {
        let m = |c: &CellId| map.get(c).copied().unwrap_or(*c);
        let mut out = Vec::new();
        for f in frames {
            out.push(match f {
                Frame::Code(cf) => {
                    // A clause frame that waits at its `resume` waits in the
                    // copy too (A4 of the fact oracle).
                    let key = if crate::oracle::facts::tracked(cf.uid) {
                        cf.uid
                    } else {
                        cf.wait
                    };
                    let wait = match (key, self.facts.as_mut()) {
                        (0, _) | (_, None) => 0,
                        (k, Some(fo)) => fo.copy_wait(k, map),
                    };
                    let stack = cf
                        .stack
                        .iter()
                        .map(|v| remap_conts(self.heap.remap(v, map), kmap))
                        .collect();
                    Frame::Code(CodeFrame {
                        code: Rc::clone(&cf.code),
                        pc: cf.pc,
                        slots: cf.slots.iter().map(|s| s.as_ref().map(m)).collect(),
                        caps: cf.caps.iter().map(m).collect(),
                        owned: cf.owned.iter().map(m).collect(),
                        stack,
                        temps: cf.temps.iter().map(m).collect(),
                        henv: cf.henv.clone(),
                        saved_henv: cf.saved_henv.clone(),
                        chain: cf.chain.as_ref().map(|cs| cs.iter().map(m).collect()),
                        // The fact oracle does not follow a copied frame
                        // (group D, stage F16).
                        uid: 0,
                        wait,
                    })
                }
                Frame::Handle(h) => Frame::Handle(HandleMark {
                    id: h.id,
                    clauses: h
                        .clauses
                        .iter()
                        .map(|(op, code, cells)| (*op, *code, cells.iter().map(m).collect()))
                        .collect(),
                    outer: h.outer.clone(),
                }),
                Frame::Clause { cont } => Frame::Clause {
                    cont: kmap.get(cont).copied().unwrap_or(*cont),
                },
                // Each copy of a `with_timeout` block has a timeout of its own.
                Frame::Timeout { id, henv } => {
                    let new = self.fresh_id();
                    self.copy_timeout(*id, new);
                    Frame::Timeout {
                        id: new,
                        henv: henv.clone(),
                    }
                }
                other => other.clone(),
            });
        }
        out
    }

    // -----------------------------------------------------------------------
    // Root handlers
    // -----------------------------------------------------------------------

    /// Handles an operation that no user handler takes: the `std.rt` root
    /// handlers, or the simulation when `sim.run` is active.
    fn root_op(&mut self, effect: EffectId, op: usize, args: Vec<Value>) -> R<Flow> {
        let Some(e) = self.rt.prog.effects.get(effect.index()) else {
            return Err(self.fault("internal: bad effect"));
        };
        let opname = e.ops.get(op).map_or("", |o| o.name.as_str()).to_string();
        let ename = e.name.clone();
        if !e.is_std {
            return Err(self.fault(format!("no handler for `{ename}.{opname}` on this task")));
        }
        // A failure of a task goes to the task that joins it, also with no runtime.
        let child = self.tasks.get(self.cur).is_some_and(|t| t.scope.is_some());
        let to_joiner = ename == "Fail" && child;
        let sim = self.sim_of(self.cur);
        if self.opts.no_runtime && sim.is_none() && !to_joiner {
            return Err(self.fault(format!("no runtime: nothing handles `{ename}.{opname}`")));
        }
        let arg = args.into_iter().next();
        match (ename.as_str(), opname.as_str()) {
            ("Log", level) => {
                let msg = arg.map(|v| self.show(&v)).unwrap_or_default();
                self.err_line(&format!("{level}: {msg}"));
                self.deliver(Value::Unit)
            }
            ("Fail", _) => {
                let msg = arg.map(|v| self.show(&v)).unwrap_or_default();
                let span = self.span_now();
                Ok(self.abort_task(TaskResult::Failed {
                    msg,
                    kind: ErrorKind::Failed,
                    span,
                }))
            }
            ("Clock", "now") => {
                let start = sim.and_then(|s| self.sims.get(s)).map_or(0, |s| s.start);
                let now = self.now.saturating_sub(start);
                self.deliver(Value::Dur(now))
            }
            ("Clock", "sleep") => {
                let d = match arg.map(|v| self.deref_value(v)).transpose()? {
                    Some(Value::Dur(d)) => d,
                    Some(Value::Int(i)) => u64::try_from(i).unwrap_or(0),
                    _ => 0,
                };
                Ok(self.sleep_for(d))
            }
            ("Rand", _) => {
                let rng = match sim.and_then(|s| self.sims.get_mut(s)) {
                    Some(s) => &mut s.rand,
                    None => &mut self.rand_rng,
                };
                let r = rng.next_u64() >> 1;
                self.deliver(Value::Int(i64::try_from(r).unwrap_or(0)))
            }
            _ => Ok(self.yield_now()),
        }
    }

    /// Suspends the current task for `d` milliseconds of virtual time.
    pub(crate) fn sleep_for(&mut self, d: u64) -> Flow {
        if let Some(f) = self.check_interrupt() {
            return f;
        }
        let task = self.cur;
        let seq = self.wait_seq();
        let at = self.now.saturating_add(d);
        self.add_timer(
            at,
            Timer::Wake {
                task,
                seq,
                value: Value::Unit,
            },
        );
        self.block(Wait::Sleep, SuspendReason::Sleep)
    }

    /// Yields at a suspension point. The task stays ready.
    pub(crate) fn yield_now(&mut self) -> Flow {
        if let Some(f) = self.check_interrupt() {
            return f;
        }
        let cur = self.cur;
        let t = self.task();
        t.suspended = true;
        t.wake = Some(Value::Unit);
        self.trace.push(TraceEvent::Suspend {
            task: cur,
            reason: SuspendReason::Yield,
        });
        Flow::Yield
    }
}

/// Returns the continuations of the clause frames in `frames`.
fn clause_conts(frames: &[Frame]) -> Vec<ContId> {
    frames
        .iter()
        .filter_map(|f| match f {
            Frame::Clause { cont } => Some(*cont),
            _ => None,
        })
        .collect()
}

/// Returns `v` with each continuation of `kmap` replaced by its copy.
fn remap_conts(v: Value, kmap: &BTreeMap<ContId, ContId>) -> Value {
    if kmap.is_empty() {
        return v;
    }
    match v {
        Value::Cont(k) => Value::Cont(kmap.get(&k).copied().unwrap_or(k)),
        Value::Tuple(vs) => Value::Tuple(vs.into_iter().map(|x| remap_conts(x, kmap)).collect()),
        Value::List(vs) => Value::List(vs.into_iter().map(|x| remap_conts(x, kmap)).collect()),
        Value::Struct(mut o) => {
            let fields = std::mem::take(&mut o.fields);
            o.fields = fields.into_iter().map(|x| remap_conts(x, kmap)).collect();
            Value::Struct(o)
        }
        Value::Enum(mut e) => {
            let fields = std::mem::take(&mut e.fields);
            e.fields = fields.into_iter().map(|x| remap_conts(x, kmap)).collect();
            Value::Enum(e)
        }
        other => other,
    }
}

/// Returns the value at path `at` inside the value `v`: parts of structs,
/// tuples and payloads of variants.
fn value_at<'v>(v: &'v Value, at: &[u32]) -> Option<&'v Value> {
    let mut v = v;
    for &i in at {
        let i = i as usize;
        v = match v {
            Value::Tuple(vs) | Value::List(vs) => vs.get(i),
            Value::Struct(o) => o.fields.get(i),
            Value::Enum(e) => e.fields.get(i),
            _ => None,
        }?;
    }
    Some(v)
}

/// Returns the value at path `at` inside the value `v` for writing.
fn value_mut<'v>(v: &'v mut Value, at: &[u32]) -> Option<&'v mut Value> {
    let mut v = v;
    for &i in at {
        let i = i as usize;
        v = match v {
            Value::Tuple(vs) | Value::List(vs) => vs.get_mut(i),
            Value::Struct(o) => o.fields.get_mut(i),
            Value::Enum(e) => e.fields.get_mut(i),
            _ => None,
        }?;
    }
    Some(v)
}

/// Puts each closure in the copy value `v` that owns cells into `out`. A
/// copy value stays in its cell at the end of its scope, so the unwinder
/// looks into it for these closures.
fn owning_closures(v: &Value, out: &mut Vec<Value>) {
    let mut work = vec![v];
    while let Some(v) = work.pop() {
        match v {
            Value::Closure(c) if !c.owned.is_empty() => out.push(Value::Closure(Rc::clone(c))),
            Value::Tuple(vs) => work.extend(vs.iter()),
            Value::Struct(o) => work.extend(o.fields.iter()),
            Value::Enum(e) => work.extend(e.fields.iter()),
            _ => {}
        }
    }
}

/// A frame of the walk from the frame of a handled body down to the clause
/// frame (plan stage R0z Z4 Part B, [`nested_chain`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Below {
    /// A code frame, with its `uid`.
    Code(u64),
    /// The mark of a `handle`.
    Mark,
    /// A clause frame, with its continuation.
    Clause(ContId),
    /// Another frame (a scope, a marker of `sim.run` or `with_timeout`, a
    /// fork, an unwinding).
    Other,
}

/// The frame directly above frame `i` of `frames` (the frames above the mark
/// of a handler, the bottom first), for A5 of the fact oracle (stage O95):
/// for the mark of a clause, the `uid` of the clause frame above the mark.
fn over(frames: &[Frame], i: usize) -> Over {
    match frames.get(i + 1) {
        None => Over::Top,
        Some(Frame::Handle(_)) => Over::Handle,
        Some(Frame::Code(_)) => Over::Code,
        Some(Frame::Clause { .. }) => Over::Clause,
        Some(Frame::Unwind(_)) => Over::Unwind,
        Some(_) => Over::Other,
    }
}

/// The kind of frame `f` for the walks of the fact oracle ([`nested_chain`],
/// [`clause_owner`]).
const fn below(f: &Frame) -> Below {
    match f {
        Frame::Code(cf) => Below::Code(cf.uid),
        Frame::Handle(_) => Below::Mark,
        Frame::Clause { cont } => Below::Clause(*cont),
        _ => Below::Other,
    }
}

/// The clause frame of the activation of continuation `k` (issue #96):
/// `frames` are the frames of the task, the bottom first. A `perform` pushes
/// the mark of the clause with its continuation and then the clause frame,
/// and each continuation has its own id (a copy of a mark in a `multi`
/// continuation gets a new id). So the clause frame is the frame directly
/// above the last mark with `k`. The search does not depend on the frames
/// above the clause frame (a scope body, a handled body, a block of
/// `sim.run` or `with_timeout`). `None` if no mark has `k` (a `resume` on
/// the stack of a task), if the frame above the mark is not a code frame,
/// or if the oracle does not follow that frame (a copied frame, `uid` 0, or
/// a frame of a scope body).
fn clause_owner(frames: impl DoubleEndedIterator<Item = Below>, k: ContId) -> Option<u64> {
    let mut above = None;
    for f in frames.rev() {
        if f == Below::Clause(k) {
            return match above {
                Some(Below::Code(uid)) if crate::oracle::facts::tracked(uid) => Some(uid),
                _ => None,
            };
        }
        above = Some(f);
    }
    None
}

/// The chain below the frame of a handled body: `frames` are the frames of
/// the task, the bottom first, and the last one is the frame of the handled
/// body. From the top down, only code frames and marks come before the first
/// clause frame. The result is the continuation of that clause frame and the
/// `uid`s of the code frames (the top first). `None` if another frame comes
/// first, if there is no clause frame, or if there are fewer than two code
/// frames (the handled body and the clause body).
fn nested_chain(frames: impl DoubleEndedIterator<Item = Below>) -> Option<(ContId, Vec<u64>)> {
    let mut uids: Vec<u64> = Vec::new();
    for f in frames.rev() {
        match f {
            Below::Code(uid) => uids.push(uid),
            Below::Mark => {}
            Below::Clause(cont) => return (uids.len() >= 2).then_some((cont, uids)),
            Below::Other => return None,
        }
    }
    None
}

/// What the hook of the fact oracle does at a `resume` in a frame that is
/// not a clause frame (plan stage R0z Z4 Part B, [`nested_check`]).
#[derive(Clone, Debug, PartialEq, Eq)]
enum Nested {
    /// No record and no `resumes_at`: not a resume point of a clause here.
    Skip,
    /// The continuation of the clause frame and the code frames that wait.
    Check(ContId, Vec<u64>),
    /// A failure of the oracle, with its text.
    Fail(&'static str),
}

/// The text of a record with no `resumes_at` ([`nested_check`]).
const NESTED_NO_FACT: &str = "fact oracle (nested resume): a `resume` in a handled body with a record of the IR has no `resumes_at` in the facts";

/// The text of a record whose frames below are wrong ([`nested_check`]).
const NESTED_BAD_FRAMES: &str = "fact oracle (nested resume): below a `resume` in a handled body with a record of the IR, the frames down to the clause frame are not only the marks of the `handle`s and the code frames of the chain";

/// The text of `resumes_at` with no record ([`nested_check`]).
const NESTED_NO_RECORD: &str = "fact oracle (nested resume): the facts have `resumes_at` at a `resume` of a frame that is not a clause frame, and the IR has no record of a handled body there";

/// The decision of the hook at a `resume` in a frame that is not a clause
/// frame (plan stage R0z Z4 Part B, review rounds 1 and 2). `record` is true
/// if the IR has a record of the handled body of the frame at a `Resume`
/// (`FactOracle::nested_record`), `at` if the facts have `resumes_at` at a
/// `resume` node of the location of the frame (`FactOracle::at_nested_resume`),
/// and `chain` is [`nested_chain`]. Both must agree: a record needs
/// `resumes_at` and a good chain, and `resumes_at` needs a record. No older
/// stage gives `resumes_at` at a `resume` of such a frame: a `resume` of a
/// clause body (also of a kont region of Z4 there) is in a clause frame, and
/// a scope body of Z5 is a light frame that the oracle does not follow.
fn nested_check(record: bool, at: bool, chain: Option<(ContId, Vec<u64>)>) -> Nested {
    match (record, at, chain) {
        (false, false, _) => Nested::Skip,
        (true, false, _) => Nested::Fail(NESTED_NO_FACT),
        (false, true, _) => Nested::Fail(NESTED_NO_RECORD),
        (true, true, None) => Nested::Fail(NESTED_BAD_FRAMES),
        (true, true, Some((cont, uids))) => Nested::Check(cont, uids),
    }
}

/// The decision of the hook at a `resume` in the block of a call of
/// `sim.run` or `with_timeout` (plan stage R0z Z4b, review rounds 1 and 2 of
/// Z4 Part B): `record` is true if the IR has a record of a runtime resume
/// node at the location of the clause frame (`FactOracle::runtime_record`),
/// `at` if the facts have `resumes_at` at a call there
/// (`FactOracle::at_runtime_resume`). Both must agree; only Z4b gives
/// `resumes_at` at a call. `Ok(true)`: the checks of the node run.
///
/// # Errors
///
/// The text of a failure of the oracle.
const fn runtime_check(record: bool, at: bool) -> Result<bool, &'static str> {
    match (record, at) {
        (true, false) => Err("fact oracle (runtime resume): a call with a record of the IR has no `resumes_at` in the facts"),
        (false, true) => Err("fact oracle (runtime resume): the facts have `resumes_at` at a call, and the IR has no record of a runtime resume node there"),
        (true, true) => Ok(true),
        (false, false) => Ok(false),
    }
}

#[cfg(test)]
mod tests {
    use super::{clause_owner, nested_chain, nested_check, runtime_check, Below, Nested};
    use super::{NESTED_BAD_FRAMES, NESTED_NO_FACT, NESTED_NO_RECORD};

    /// The walk below the frame of a handled body (plan stage R0z Z4 Part
    /// B): code frames and marks down to the clause frame; another frame, no
    /// clause frame, or one code frame only gives no chain.
    #[test]
    fn the_chain_below_a_handled_body() {
        use Below::{Clause, Code, Mark, Other};
        let good = [Code(1), Clause(7), Code(2), Mark, Code(3), Mark, Code(4)];
        assert_eq!(nested_chain(good.into_iter()), Some((7, vec![4, 3, 2])));
        let timeout = [Clause(7), Code(2), Other, Mark, Code(4)];
        assert_eq!(nested_chain(timeout.into_iter()), None);
        let none = [Code(2), Mark, Code(4)];
        assert_eq!(nested_chain(none.into_iter()), None);
        let one = [Clause(7), Mark, Code(4)];
        assert_eq!(nested_chain(one.into_iter()), None);
    }

    /// The clause frame of a continuation (issue #96): the frame directly
    /// above the last mark with the continuation, for each form of a resume
    /// point. No mark, a frame that the oracle does not follow, or another
    /// frame above the mark gives no frame.
    #[test]
    fn the_clause_frame_of_a_continuation() {
        use crate::oracle::facts::LIGHT;
        use Below::{Clause, Code, Mark, Other};
        // The clause frame resumes.
        let direct = [Code(1), Clause(7), Code(2)];
        assert_eq!(clause_owner(direct.into_iter(), 7), Some(2));
        // A scope body (one and two scopes: `Frame::Scope` is `Other`).
        let scope = [Code(1), Clause(7), Code(2), Other, Code(LIGHT | 3)];
        assert_eq!(clause_owner(scope.into_iter(), 7), Some(2));
        let scopes = [
            Code(1),
            Clause(7),
            Code(2),
            Other,
            Code(LIGHT | 3),
            Other,
            Code(LIGHT | 4),
        ];
        assert_eq!(clause_owner(scopes.into_iter(), 7), Some(2));
        // A handled body (plan stage R0z Z4 Part B).
        let handled = [Code(1), Clause(7), Code(2), Mark, Code(3)];
        assert_eq!(clause_owner(handled.into_iter(), 7), Some(2));
        // The block of `with_timeout` or `sim.run` (plan stage R0z Z4b).
        let block = [Code(1), Clause(7), Code(2), Other, Code(5)];
        assert_eq!(clause_owner(block.into_iter(), 7), Some(2));
        // Two activations: each continuation gives its own clause frame.
        let two = [
            Code(1),
            Clause(7),
            Code(2),
            Mark,
            Code(3),
            Clause(8),
            Code(4),
        ];
        assert_eq!(clause_owner(two.into_iter(), 8), Some(4));
        assert_eq!(clause_owner(two.into_iter(), 7), Some(2));
        // No mark with the continuation (a `resume` on the stack of a task).
        let task = [Code(1), Code(5)];
        assert_eq!(clause_owner(task.into_iter(), 7), None);
        assert_eq!(clause_owner(direct.into_iter(), 9), None);
        // A copied clause frame (`uid` 0) above a mark with a new id.
        let copy = [Code(1), Clause(9), Code(0), Mark, Code(0)];
        assert_eq!(clause_owner(copy.into_iter(), 9), None);
        // A frame of a scope body directly above the mark, or no code frame.
        let light = [Clause(7), Code(LIGHT | 3)];
        assert_eq!(clause_owner(light.into_iter(), 7), None);
        let top = [Code(1), Clause(7)];
        assert_eq!(clause_owner(top.into_iter(), 7), None);
        let mark = [Clause(7), Other, Code(2)];
        assert_eq!(clause_owner(mark.into_iter(), 7), None);
    }

    /// The hook is strict in both ways (review rounds 1 and 2 of plan stage
    /// R0z Z4 Part B): a record with no `resumes_at`, a record with bad frames
    /// below it, and `resumes_at` with no record each fail.
    #[test]
    fn the_record_and_the_facts_must_agree() {
        let chain = Some((7, vec![4, 2]));
        assert_eq!(nested_check(false, false, None), Nested::Skip);
        assert_eq!(nested_check(false, false, chain.clone()), Nested::Skip);
        assert_eq!(
            nested_check(true, true, chain.clone()),
            Nested::Check(7, vec![4, 2])
        );
        assert_eq!(
            nested_check(true, false, chain.clone()),
            Nested::Fail(NESTED_NO_FACT)
        );
        assert_eq!(
            nested_check(true, true, None),
            Nested::Fail(NESTED_BAD_FRAMES)
        );
        assert_eq!(
            nested_check(false, true, chain),
            Nested::Fail(NESTED_NO_RECORD)
        );
        assert_eq!(
            nested_check(false, true, None),
            Nested::Fail(NESTED_NO_RECORD)
        );
        assert_eq!(runtime_check(true, true), Ok(true));
        assert_eq!(runtime_check(false, false), Ok(false));
        assert!(runtime_check(true, false).is_err());
        assert!(runtime_check(false, true).is_err());
    }
}
