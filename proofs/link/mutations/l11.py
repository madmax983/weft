# DESC: `consume_or_fault` reports `Twice` for an aborted value (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/lifecycle.rs"
sub(d,f,"            r == Err::<(), ConsumeFault>(ConsumeFault::Twice) <==> old(self).state\n                == LinState::Consumed,","            r == Err::<(), ConsumeFault>(ConsumeFault::Twice) <==> old(self).state\n                != LinState::Live,")
sub(d,f,"            r == Err::<(), ConsumeFault>(ConsumeFault::AfterAbort) <==> old(self).state\n                == LinState::Aborted,","            r != Err::<(), ConsumeFault>(ConsumeFault::AfterAbort),")
sub(d,f,"                LinState::Aborted => Err(ConsumeFault::AfterAbort),","                LinState::Aborted => Err(ConsumeFault::Twice),")
