//! Compiled code: a stack machine with explicit frames.
//!
//! Each function, closure, handler clause, `handle` body and `scope` body is one
//! [`Code`] unit. A frame runs one unit. Because the frames are data, a perform
//! can capture the frames up to its handler as a delimited continuation.

use std::rc::Rc;

use weft_sema::program::{EffectId, FnId};
use weft_sema::types::{AdtId, IntTy};
use weft_syntax::ast::{BinOp, Span};

use crate::value::CodeId;

/// The compiled program (see [`crate::compile_ir`]).
#[derive(Debug)]
pub struct Compiled {
    /// All code units.
    pub codes: Vec<Rc<Code>>,
    /// The code of each function with a body.
    pub fn_code: Vec<Option<CodeId>>,
    /// The tests: name and code.
    pub tests: Vec<(String, CodeId)>,
}

/// A variable reference: a local slot or a captured cell.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VarRef {
    /// A slot of the frame.
    Local(u32),
    /// A captured cell of the closure.
    Cap(u32),
}

/// A literal in a pattern.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LitPat {
    /// An integer.
    Int(i64),
    /// A boolean.
    Bool(bool),
    /// A string.
    Str(Rc<str>),
    /// `()`.
    Unit,
}

/// A compiled `match` pattern.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CPat {
    /// `_`.
    Wild,
    /// A binding into a slot.
    Bind(u32),
    /// A literal.
    Lit(LitPat),
    /// A tuple.
    Tuple(Vec<Self>),
    /// A variant or a positional struct pattern.
    Variant {
        /// The variant or struct name.
        name: Rc<str>,
        /// The payload patterns.
        fields: Vec<Self>,
    },
}

/// How a closure of the IR holds one capture (`docs/ir.md` 8.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CapHold {
    /// The operand is a place: the closure shares the cell there with the
    /// maker (a `Kept` capture).
    Shared,
    /// The operand is a value that the maker moved: the closure holds it in
    /// a cell of its own (a `ByMove` capture). The closure owns the cell, and
    /// a call takes its value, as for a capture of [`Op::MakeClosure`] in
    /// `owned`.
    Moved,
    /// The operand is the reference that `&x` made: the closure holds it in
    /// a cell of its own (a `ByRef` capture). A call does not take it, so
    /// each call reads through the reference. The cell is a capture cell
    /// (`SlotKind::Capture`): a copy of a frame for a `multi` continuation
    /// copies it with the closure value (issue #94).
    Ref,
    /// The operand is a copy of a capability or of a `multi` continuation:
    /// the closure holds it in a cell of its own (a `Cap` or a `Kont`
    /// capture). A call does not take it. The cell is a capture cell, as
    /// for [`CapHold::Ref`].
    Copied,
}

/// One handler clause of a `handle` expression.
#[derive(Clone, Debug)]
pub struct ClauseSpec {
    /// The operation index in the effect.
    pub op: usize,
    /// The clause code. Its parameters are the operation arguments, then `resume`.
    pub code: CodeId,
    /// The captured variables.
    pub caps: Vec<VarRef>,
}

/// A compiled `handle` expression.
#[derive(Clone, Debug)]
pub struct HandleSpec {
    /// The handled effect.
    pub effect: EffectId,
    /// The clauses.
    pub clauses: Vec<ClauseSpec>,
    /// The handled computation, as a closure with no parameters.
    pub body: CodeId,
    /// The variables that the body captures.
    pub body_caps: Vec<VarRef>,
    /// The handled body takes the capability of the handler as its one
    /// parameter (the code of the IR compiler, `docs/ir.md` 8.1). The code of
    /// the AST compiler takes no parameter.
    pub cap: bool,
}

/// One step of the place of an [`Op::UnwindValue`] (`docs/ir.md` 8.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnwindStep {
    /// Part `i` of a struct, a tuple or the payload of a variant.
    Part(u32),
    /// The payload of variant `v`. If the value has another variant, the
    /// place names no value, and the unwinder does nothing.
    Variant(u32),
    /// The target of a `Box`.
    Deref,
    /// All the elements of a `Vec` or an array.
    Elems,
}

/// One instruction.
#[derive(Clone, Debug)]
pub enum Op {
    /// Pushes `()`.
    Unit,
    /// Pushes an integer.
    Int(i64),
    /// Pushes a boolean.
    Bool(bool),
    /// Pushes a string.
    Str(Rc<str>),
    /// Pushes a duration in milliseconds.
    Dur(u64),
    /// Pushes the place of a variable.
    Var(VarRef),
    /// Pops a value into a new cell for a slot.
    Bind(u32),
    /// Makes a slot with no value (`let x` without `=`).
    BindEmpty(u32),
    /// Ends the life of slots at the end of a scope.
    DropSlots(Vec<u32>),
    /// Place to place: a field by name. Follows references, boxes and `Rc`.
    Field(Rc<str>),
    /// `[place, index]` to place: an element.
    Index,
    /// Value to place: a temporary cell.
    ToTemp,
    /// Place to value: copies a copy value and moves any other value.
    Read,
    /// Place to reference.
    Borrow,
    /// Place to a slice of all its elements (`&x[]`).
    BorrowAll,
    /// `[value, place]`: stores the value and drops the old one.
    Store,
    /// `[value, place]`: a compound assignment. The new value must fit in the
    /// integer type, if any (see [`Op::CheckInt`]).
    CompoundStore(BinOp, Option<IntTy>),
    /// Drops the top value.
    Pop,
    /// Drops the value under the top value.
    Nip,
    /// A binary operator.
    Bin(BinOp),
    /// `-x`.
    Neg,
    /// Faults if the integer on top of the stack does not fit in the integer
    /// type that semantic analysis gives the expression (`FnFacts::int_ops`).
    CheckInt(IntTy),
    /// `!x`.
    Not,
    /// Jumps.
    Jump(usize),
    /// Pops a boolean and jumps if it is false.
    JumpIfFalse(usize),
    /// Pops a boolean and jumps if it is true.
    JumpIfTrue(usize),
    /// A loop back-edge: the scheduler may preempt here.
    BackEdge,
    /// Records the stack heights at the start of a loop.
    LoopEnter,
    /// Forgets the innermost loop.
    LoopExit,
    /// Leaves a loop: restores the stack heights, then jumps.
    Break(usize),
    /// Starts a statement: temporaries made after this point belong to it.
    StmtBegin,
    /// Ends a statement: drops its temporaries.
    StmtEnd,
    /// Returns the top value from the frame.
    Return,
    /// Pops `n` values into a tuple.
    Tuple(u32),
    /// Pops `n` values into a new `Vec`.
    MakeVec(u32),
    /// Pops values into a struct. `fields[i]` is the field of the `i`-th value.
    MakeStruct {
        /// The struct.
        adt: AdtId,
        /// The field index of each popped value, in push order.
        fields: Vec<u32>,
        /// The number of fields.
        total: u32,
    },
    /// Pops `n` values into an enum variant.
    MakeEnum {
        /// The enum.
        adt: AdtId,
        /// The variant.
        variant: u32,
        /// The number of payload values.
        n: u32,
    },
    /// Splits a tuple (or a reference to one) into `n` values. The first is on top.
    Untuple(u32),
    /// Destructures a struct into `n` field values and consumes a linear struct.
    Unstruct(u32),
    /// Pops `n` strings and pushes their concatenation.
    Concat(u32),
    /// Converts the top value to its display string.
    ToStr,
    /// Tests the place on top against a pattern; binds on success, else jumps.
    Match {
        /// The pattern.
        pat: Rc<CPat>,
        /// Where to go if the pattern does not match.
        fail: usize,
    },
    /// Calls a function item with `n` arguments.
    Call {
        /// The function.
        f: FnId,
        /// The number of arguments.
        n: u32,
    },
    /// Calls `[callee, args...]`.
    CallValue(u32),
    /// Calls a method on `[receiver place, args...]`.
    CallMethod {
        /// The method name.
        name: Rc<str>,
        /// The number of arguments after the receiver.
        n: u32,
        /// The span of the first argument (a spawned closure).
        arg_span: Span,
    },
    /// Performs an effect operation with `n` arguments.
    Perform {
        /// The effect.
        effect: EffectId,
        /// The operation index.
        op: usize,
        /// The number of arguments.
        n: u32,
    },
    /// Performs operation `op` through the capability under the `n`
    /// arguments (`docs/ir.md` 8.1). The effect is the effect of the
    /// capability. The machine finds the handler in the lexical handlers, as
    /// for [`Op::Perform`].
    PerformCap {
        /// The operation index in the effect.
        op: usize,
        /// The number of arguments.
        n: u32,
    },
    /// Makes a closure.
    MakeClosure {
        /// The code.
        code: CodeId,
        /// The captured variables.
        caps: Vec<VarRef>,
        /// The indexes in `caps` of the captures that the closure takes by
        /// value: it moves each value into a cell of its own.
        owned: Vec<u32>,
        /// The closure expression. The checker names the tasks that run the
        /// closure by it (`stealable`).
        span: Span,
    },
    /// Makes a closure of the IR (`docs/ir.md` 8.1). It pops one operand
    /// for each capture: a place for a [`CapHold::Shared`] capture, else a
    /// value.
    MakeClosureIr {
        /// The code.
        code: CodeId,
        /// How the closure holds each capture, in the order of the fields of
        /// the environment.
        holds: Vec<CapHold>,
        /// The closure expression.
        span: Span,
    },
    /// Pushes a function item as a value.
    FnValue(FnId),
    /// Installs a handler and runs its body.
    Handle(Rc<HandleSpec>),
    /// Starts a scope and runs its body. The body takes the scope capability.
    Scope {
        /// The body code.
        code: CodeId,
        /// The captured variables.
        caps: Vec<VarRef>,
    },
    /// Waits for the children of the scope in a slot.
    ScopeWait(u32),
    /// Runs `n` closures as tasks and waits for all of them.
    Fork {
        /// The number of branches.
        n: u32,
        /// The span of each branch.
        spans: Vec<Span>,
    },
    /// Prints `n` values.
    Print(u32),
    /// Pops a boolean and fails if it is false.
    Assert,
    /// `[lo, hi]` to a range iterator.
    RangeIter,
    /// Place to an iterator over references to the elements.
    ElemIter,
    /// Advances the iterator in a slot, or jumps to the exit.
    IterNext {
        /// The slot of the iterator.
        slot: u32,
        /// The loop exit.
        exit: usize,
    },
    /// A compile-time error that becomes a run-time error here.
    Fault(Rc<str>),
    /// Place to place: part `i` of a struct, a tuple or the payload of a
    /// variant. It follows no pointer: the IR writes each `Deref`
    /// (`docs/ir.md` 8.1).
    Part(u32),
    /// Place to place: the payload of variant `v` of the enum value at the
    /// place. The place stays the same: the payload values are the parts of
    /// the enum value. If the value has another variant, the run stops
    /// (`docs/ir.md` 8.1): an operand can give the base another variant
    /// after the test of the variant (a receiver place, 5.19).
    Variant(u32),
    /// Place to place: follows the pointer at the place (a reference, a
    /// `Box` or an `Rc`). A slice stays at its place: `Index`, `Bounds`,
    /// `Len` and `ElemIter` read its range there.
    Deref,
    /// Place to value: the number of elements of a `Vec` or a slice.
    Len,
    /// Place to value: the index of the variant of an enum value.
    Tag,
    /// Pops a place of a closure value and pushes `true` if the value is a
    /// closure with one of the codes (plan stage R0z Z6: the test of a
    /// dispatch). It reads the place. Another value gives `false`.
    ClosureIs(Vec<CodeId>),
    /// Pops an integer or a boolean, and jumps to the target of its value
    /// (`false` is 0, `true` is 1), else to `otherwise`.
    JumpTable {
        /// The value and the target of each arm.
        arms: Vec<(u128, usize)>,
        /// The target for each other value.
        otherwise: usize,
    },
    /// `[place, index]`: faults if the index is not below the number of
    /// elements at the place. It pushes nothing.
    Bounds,
    /// Place to value: moves the value out of the place and leaves `Moved`
    /// there, also for a copy value (a `move` of the IR).
    Take,
    /// Pops a place, drops its value and leaves `Moved` there.
    DropPlace,
    /// Pops a place and finishes the linear record of the struct there, if
    /// it has one.
    Consume,
    /// Gives a slot a new temporary cell with no value (`Live` of an IR
    /// temporary). The cell goes on the temporary list of the frame.
    LiveTemp(u32),
    /// Ends the temporary cell of a slot (`Dead` of an IR temporary): drops
    /// its value and takes it off the temporary list of the frame.
    EndTemp(u32),
    /// Unwind mode (`docs/ir.md` 8.2): finishes the value at the place
    /// `var` and `path`. The unwinder takes each live linear value out of
    /// it and runs its `on abort` before the next op of the chain. A place
    /// that names no value (a moved value, another variant) does nothing.
    UnwindValue {
        /// The cell of the local.
        var: VarRef,
        /// The steps from the local to the place.
        path: Vec<UnwindStep>,
    },
    /// Unwind mode: aborts the continuation in a slot if it is fresh. Its
    /// frames unwind before the next op of the chain. A continuation that
    /// is no longer fresh, or a moved one, does nothing.
    UnwindKont(u32),
    /// Unwind mode: the end of the cleanup chain. The frame leaves the
    /// unwinding. The unwinder scans the cells of the frame: a live linear
    /// value there is an error of the chain (an oracle check).
    UnwindExit,
    /// The entry of a copy region (plan stage R0k-b1', `docs/ir.md` 6.1):
    /// the function value in a cell. The code of the region runs with the
    /// handlers of the value: the frame keeps its own handlers and takes
    /// those of a closure (a function item runs with the handlers of the
    /// frame). It takes the handlers of the value, not the value, so it is
    /// not a read of the cell for the oracles.
    ///
    /// `code` is the code of the closure that the region copies, and `also`
    /// the code of each other closure that the value can be (plan stage R0z
    /// Z3: copies of the same closure). With the fact oracle on, the value
    /// must be a closure with one of them (plan stage R0k-b2): a copy
    /// replaces the run by the body of one closure, so the facts of the
    /// region hold only for a run of those closures.
    PushHenv {
        /// The cell of the closure value.
        var: VarRef,
        /// The code of the copied closure.
        code: CodeId,
        /// The code of the other closures that the value can be.
        also: Vec<CodeId>,
    },
    /// The cell of capture `k` of the closure value at the place on the stack
    /// (plan stage R0k-b2, the environment local of a copy region): a `Kept`
    /// capture shares the cell of the variable, a `ByMove` capture has a cell
    /// of the closure. It takes the cell, not the value, so it is not a read
    /// of the place for the oracles.
    EnvCell(u32),
    /// An exit of a copy region: the frame gets back the handlers that it
    /// had at the entry of the region.
    PopHenv,
    /// The entry of a body that the copies of the fact generator say never
    /// runs (plan stage R0z C16, `weft_ir::Program::never_runs`: a closure
    /// whose only runs are copy regions, a closure that no code runs, or a
    /// body inside one). With the fact oracle on, the op is a failure of the
    /// fact oracle: the facts do not have the runs of the clauses of that
    /// body. Else it does nothing.
    NeverRuns,
}

/// The IR location of an op (`docs/ir.md` 8.1): the body, the block and the
/// index of the statement in the block. The terminator has the index after
/// the last statement.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct IrLoc {
    /// The body.
    pub body: u32,
    /// The block.
    pub block: u32,
    /// The statement, or the number of statements for the terminator.
    pub stmt: u32,
}

/// What a code unit is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CodeKind {
    /// A function body.
    Fn(FnId),
    /// A test body.
    Test,
    /// A closure.
    Closure,
    /// A handler clause.
    Clause,
    /// The body of a `handle` expression.
    HandleBody,
    /// The body of a `scope`.
    ScopeBody,
}

/// One compiled code unit.
#[derive(Clone, Debug)]
pub struct Code {
    /// The name, for errors.
    pub name: String,
    /// The kind.
    pub kind: CodeKind,
    /// The instructions.
    pub ops: Vec<Op>,
    /// The source span of each instruction.
    pub spans: Vec<Span>,
    /// The number of slots.
    pub n_slots: u32,
    /// The number of parameters: they are slots `0..n_params`.
    pub n_params: u32,
    /// The source unit of the code. Its spans are byte offsets in that unit.
    pub unit: usize,
    /// The number of slots at the end of the slots that hold temporary
    /// cells. A temporary cell is also on the temporary list of the frame,
    /// so the unwinder finds it there and not with the slots. The AST
    /// compiler gives 0.
    pub temp_slots: u32,
    /// The IR location of each instruction. Empty for code of the AST
    /// compiler.
    pub locs: Vec<IrLoc>,
    /// The IR local of each slot. Empty for code of the AST compiler.
    pub slot_locals: Vec<u32>,
    /// The landing pads (`docs/ir.md` 8.2): the index of each op that can
    /// abort the frame, and the index of the first op of its cleanup chain,
    /// in the order of the ops. Empty for code of the AST compiler: the
    /// unwinder scans its frames.
    pub pads: Vec<(usize, usize)>,
}

impl Code {
    /// Returns the number of slots that are not temporary cells.
    pub const fn local_slots(&self) -> usize {
        self.n_slots.saturating_sub(self.temp_slots) as usize
    }

    /// Returns the first op of the cleanup chain of the op at `at`, if the
    /// op has a landing pad.
    pub fn pad(&self, at: usize) -> Option<usize> {
        self.pads
            .binary_search_by_key(&at, |&(op, _)| op)
            .ok()
            .and_then(|i| self.pads.get(i))
            .map(|&(_, pad)| pad)
    }
}
