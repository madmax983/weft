//! Verified state machines for one-shot continuations and linear values.
//!
//! The interpreter uses these types at run time. The proofs show that a `once`
//! continuation resumes at most once, and that a linear value is consumed or
//! aborted at most once. They do not show that each linear value is finished:
//! the static checker (W0601, W0602) and the unwinder of the interpreter must
//! do that.
//!
//! `proofs/link` includes this file (`proofs/link/src/lifecycle_link.rs`). It
//! proves that each operation is a step of the continuation and resource
//! records of the effects model, and that each operation fails where the
//! model step is an error, and that `fork_multi` is the copy step of a
//! `multi` resume. Two differences are about `multi` continuations. A resume
//! after `drop_now` or after `end` fails, but the model allows a resume of a
//! used `multi` continuation. Each copy of a clause frame gets a record of
//! its own (`fork_multi`), but the model shares one record between the
//! copies. Since track P stage L4, the model aborts a fresh `multi`
//! continuation at a drop, as `drop_now` does.
//!
//! `Continuation` and `Linear` are not `Copy` and not `Clone`, and they are
//! `non_exhaustive`. Thus code outside this crate makes a record only with
//! `new` or with `Continuation::fork_multi`. Rust's affine types then keep
//! one exec record for each record that the interpreter makes. The fields
//! stay public for the specs: Verus does not let the specs of a public
//! function read a private field. Thus code outside this crate can still
//! write a field. The interpreter does not do that. A copy of the frames
//! of a `multi` continuation gets the records of its clause frames from
//! `fork_multi`. Its spec is the copy step of the model (`fork_linked`).
//! `cargo xtask verify` runs the link. Run `cargo xtask verify-crate link` after a
//! change to a spec in this file.

use vstd::prelude::*;

verus! {

/// The state of a captured continuation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ContState {
    /// Captured and not used.
    Fresh,
    /// Resumed at least once.
    Resumed,
    /// Dropped without a resume: the computation aborted.
    Dropped,
}

/// Why a continuation operation failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ContError {
    /// A `once` continuation was resumed a second time.
    AlreadyResumed,
    /// The continuation was dropped before.
    AlreadyDropped,
}

/// A continuation handle with its affinity.
///
/// It is not `Copy` and not `Clone`: each record is one record of the
/// effects model. `fork_multi` makes the record of a copy of a clause frame.
#[derive(Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Continuation {
    /// The current state.
    pub state: ContState,
    /// True if the operation is `multi`.
    pub multi: bool,
}

impl Continuation {
    /// Makes a fresh continuation.
    pub const fn new(multi: bool) -> (r: Self)
        ensures
            r.state == ContState::Fresh,
            r.multi == multi,
    {
        Self { state: ContState::Fresh, multi }
    }

    /// Makes the record of a copy of a clause frame. A resume of a `multi`
    /// continuation copies its frames. Each copy of a clause frame in them
    /// gets a new record with the state and the mode of the record of the
    /// original frame. The record does not change.
    ///
    /// For a fresh `once` record, the model shares one record between the
    /// copies. The checker lets no copy resume it (the multi rule, E5): the
    /// continuation is dead in each copy (`fork_linked`).
    #[must_use]
    pub const fn fork_multi(&self) -> (r: Self)
        ensures
            r == *self,
    {
        Self { state: self.state, multi: self.multi }
    }

    /// Records a resume. A `once` continuation accepts only one resume.
    pub const fn resume(&mut self) -> (r: Result<(), ContError>)
        ensures
            final(self).multi == old(self).multi,
            old(self).state == ContState::Dropped ==> r == Err::<(), ContError>(
                ContError::AlreadyDropped,
            ) && *final(self) == *old(self),
            old(self).state == ContState::Resumed && !old(self).multi ==> r == Err::<(), ContError>(
                ContError::AlreadyResumed,
            ) && *final(self) == *old(self),
            r is Ok <==> (old(self).state == ContState::Fresh || (old(self).state
                == ContState::Resumed && old(self).multi)),
            r is Ok ==> final(self).state == ContState::Resumed,
    {
        match self.state {
            ContState::Dropped => Err(ContError::AlreadyDropped),
            ContState::Resumed if !self.multi => Err(ContError::AlreadyResumed),
            _ => {
                self.state = ContState::Resumed;
                Ok(())
            },
        }
    }

    /// Records a drop. Returns true if the drop aborts the computation: the
    /// continuation was never resumed. The mode does not change.
    pub const fn drop_now(&mut self) -> (aborts: bool)
        ensures
            final(self).multi == old(self).multi,
            aborts == (old(self).state == ContState::Fresh),
            aborts ==> final(self).state == ContState::Dropped,
            !aborts ==> *final(self) == *old(self),
    {
        match self.state {
            ContState::Fresh => {
                self.state = ContState::Dropped;
                true
            },
            _ => false,
        }
    }

    /// Records the end of the clause of the continuation. The handler is done
    /// with it: a later resume fails, also for a `multi` continuation. The
    /// mode does not change.
    pub const fn end(&mut self)
        ensures
            final(self).multi == old(self).multi,
            final(self).state == ContState::Dropped,
    {
        self.state = ContState::Dropped;
    }

    /// Records the exit of the clause frame of the continuation: a return of
    /// the clause or an unwind past it. It is `drop_now`, then `end` if the
    /// drop does not abort. Returns true if the exit aborts the computation:
    /// the continuation was never resumed. After the exit each resume fails
    /// (`AlreadyDropped`), also a resume by a closure that the clause gave
    /// away (the rule R-LATE, `kont_late.rs`).
    pub const fn exit_clause(&mut self) -> (aborts: bool)
        ensures
            final(self).multi == old(self).multi,
            aborts == (old(self).state == ContState::Fresh),
            final(self).state == ContState::Dropped,
    {
        let aborts = self.drop_now();
        if !aborts {
            self.end();
        }
        aborts
    }
}

/// The state of a linear value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LinState {
    /// Created and not yet finished.
    Live,
    /// Consumed on the normal path.
    Consumed,
    /// Finished by `on abort` during unwinding.
    Aborted,
}

/// A linear value's run-time record.
///
/// It is not `Copy` and not `Clone`: each record is one resource of the
/// effects model. A copy of the frames of a `multi` continuation shares the
/// record of a linear value, as the model shares the resource.
#[derive(Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Linear {
    /// The current state.
    pub state: LinState,
    /// True if the type of the value has `on abort`.
    pub on_abort: bool,
}

/// Why a linear operation failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LinError {
    /// The value is already consumed or aborted.
    NotLive,
    /// The unwinder found a live value, and its type has no `on abort`. Thus
    /// the unwinder cannot finish the value.
    NoOnAbort,
}

/// Why the interpreter stops at a consume of a linear value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConsumeFault {
    /// The value was consumed before.
    Twice,
    /// `on abort` finished the value before.
    AfterAbort,
}

impl Linear {
    /// Makes a live linear value. `on_abort` tells if its type has `on abort`.
    pub const fn new(on_abort: bool) -> (r: Self)
        ensures
            r.state == LinState::Live,
            r.on_abort == on_abort,
    {
        Self { state: LinState::Live, on_abort }
    }

    /// Consumes the value on the normal path, as `consume`. A failure tells
    /// why the value is not live. The interpreter stops with this fault.
    pub const fn consume_or_fault(&mut self) -> (r: Result<(), ConsumeFault>)
        ensures
            final(self).on_abort == old(self).on_abort,
            r is Ok <==> old(self).state == LinState::Live,
            r is Ok ==> final(self).state == LinState::Consumed,
            r == Err::<(), ConsumeFault>(ConsumeFault::Twice) <==> old(self).state
                == LinState::Consumed,
            r == Err::<(), ConsumeFault>(ConsumeFault::AfterAbort) <==> old(self).state
                == LinState::Aborted,
            r is Err ==> *final(self) == *old(self),
    {
        match self.consume() {
            Ok(()) => Ok(()),
            Err(_) => match self.state {
                LinState::Aborted => Err(ConsumeFault::AfterAbort),
                _ => Err(ConsumeFault::Twice),
            },
        }
    }

    /// Consumes the value on the normal path.
    pub const fn consume(&mut self) -> (r: Result<(), LinError>)
        ensures
            final(self).on_abort == old(self).on_abort,
            r is Ok <==> old(self).state == LinState::Live,
            r is Ok ==> final(self).state == LinState::Consumed,
            r is Err ==> r == Err::<(), LinError>(LinError::NotLive) && *final(self) == *old(self),
    {
        match self.state {
            LinState::Live => {
                self.state = LinState::Consumed;
                Ok(())
            },
            _ => Err(LinError::NotLive),
        }
    }

    /// Unwinds the value. Returns `Ok(true)` if `on abort` must run now, and
    /// `Ok(false)` if the value is already finished.
    ///
    /// `on abort` runs at most once, and only for a value that is still live.
    /// A live value with no `on abort` gives [`LinError::NoOnAbort`].
    pub const fn unwind(&mut self) -> (r: Result<bool, LinError>)
        ensures
            final(self).on_abort == old(self).on_abort,
            r == Ok::<bool, LinError>(true) <==> old(self).state == LinState::Live
                && old(self).on_abort,
            r == Ok::<bool, LinError>(true) ==> final(self).state == LinState::Aborted,
            r == Ok::<bool, LinError>(false) <==> old(self).state != LinState::Live,
            r is Err <==> old(self).state == LinState::Live && !old(self).on_abort,
            r is Err ==> r == Err::<bool, LinError>(LinError::NoOnAbort),
            r != Ok::<bool, LinError>(true) ==> *final(self) == *old(self),
    {
        match self.state {
            LinState::Live if self.on_abort => {
                self.state = LinState::Aborted;
                Ok(true)
            },
            LinState::Live => Err(LinError::NoOnAbort),
            _ => Ok(false),
        }
    }

    /// Returns true if the value is finished (consumed or aborted).
    pub const fn is_finished(&self) -> (r: bool)
        ensures
            r == (self.state != LinState::Live),
    {
        !matches!(self.state, LinState::Live)
    }
}

/// A linear value is finished at most once: after a finish, both finish
/// operations fail or do nothing.
pub proof fn lemma_finish_once(l: Linear)
    requires
        l.state != LinState::Live,
    ensures
        l.state == LinState::Consumed || l.state == LinState::Aborted,
{
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn once_continuation_resumes_once() {
        let mut k = Continuation::new(false);
        assert_eq!(k.resume(), Ok(()));
        assert_eq!(k.resume(), Err(ContError::AlreadyResumed));
        assert!(!k.drop_now());
    }

    #[test]
    fn multi_continuation_resumes_many_times() {
        let mut k = Continuation::new(true);
        assert_eq!(k.resume(), Ok(()));
        assert_eq!(k.resume(), Ok(()));
    }

    #[test]
    fn ended_multi_continuation_cannot_resume() {
        let mut k = Continuation::new(true);
        assert_eq!(k.resume(), Ok(()));
        assert_eq!(k.resume(), Ok(()));
        assert!(!k.drop_now());
        k.end();
        assert_eq!(k.resume(), Err(ContError::AlreadyDropped));
        assert!(k.multi);
    }

    #[test]
    fn dropped_continuation_aborts_once() {
        let mut k = Continuation::new(false);
        assert!(k.drop_now());
        assert!(!k.drop_now());
        assert_eq!(k.resume(), Err(ContError::AlreadyDropped));
    }

    #[test]
    fn linear_value_finishes_once() {
        let mut l = Linear::new(true);
        assert!(!l.is_finished());
        assert_eq!(l.consume(), Ok(()));
        assert_eq!(l.unwind(), Ok(false));
        assert_eq!(l.consume(), Err(LinError::NotLive));
        let mut a = Linear::new(true);
        assert_eq!(a.unwind(), Ok(true));
        assert_eq!(a.unwind(), Ok(false));
        assert_eq!(a.state, LinState::Aborted);
        assert_eq!(a.consume(), Err(LinError::NotLive));
    }

    #[test]
    fn linear_value_with_no_on_abort_does_not_unwind() {
        let mut l = Linear::new(false);
        assert_eq!(l.unwind(), Err(LinError::NoOnAbort));
        assert_eq!(l.state, LinState::Live);
        assert_eq!(l.consume(), Ok(()));
        assert_eq!(l.unwind(), Ok(false));
    }

    #[test]
    fn fork_copies_the_record() {
        let mut k = Continuation::new(true);
        let mut f = k.fork_multi();
        assert_eq!(f, Continuation::new(true));
        assert!(k.drop_now());
        assert_eq!(k.resume(), Err(ContError::AlreadyDropped));
        // The fork has its own record: the drop of `k` does not change it.
        assert_eq!(f.resume(), Ok(()));
        assert_eq!(f.state, ContState::Resumed);
        assert!(f.multi);
        let mut o = Continuation::new(false);
        assert_eq!(o.resume(), Ok(()));
        assert_eq!(o.fork_multi().state, ContState::Resumed);
    }

    #[test]
    fn consume_or_fault_tells_why() {
        let mut l = Linear::new(true);
        assert_eq!(l.consume_or_fault(), Ok(()));
        assert_eq!(l.consume_or_fault(), Err(ConsumeFault::Twice));
        let mut a = Linear::new(true);
        assert_eq!(a.unwind(), Ok(true));
        assert_eq!(a.consume_or_fault(), Err(ConsumeFault::AfterAbort));
        assert_eq!(a.state, LinState::Aborted);
        assert!(a.on_abort);
    }

    #[test]
    fn drop_keeps_the_mode() {
        for multi in [false, true] {
            let mut k = Continuation::new(multi);
            assert!(k.drop_now());
            assert_eq!(k.multi, multi);
            assert_eq!(k.state, ContState::Dropped);
        }
    }
}
