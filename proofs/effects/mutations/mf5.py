# DESC: model: a clause of a `fail` operation has a `resume` step.
# EXPECT: 190 verified, 1 error
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/model.rs", "        && prog.blocks[tf(s).block].sig.kmode != Some(Mode::Fail) && s2 == do_resume(s)", "        && s2 == do_resume(s)")
