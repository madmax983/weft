# DESC: Load: the check (`post`) gives `dst` the group of `src`, not the group of `held`.
# EXPECT: 354 verified, 3 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/model.rs",
    """        Instr::Load { dst, held, .. } => SState {
            vars: if ss.vars.contains_key(held) {
                ss.vars.insert(dst, ss.vars[held])""",
    """        Instr::Load { dst, src, held } => SState {
            vars: if ss.vars.contains_key(held) {
                ss.vars.insert(dst, ss.vars[src])""")
