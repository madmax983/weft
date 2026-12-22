# DESC: near rule: a clause that resumes first need not start with `resume`.
# EXPECT: 253 verified, 2 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/checker.rs"
sub(d, f, "        0 <= o < clauses.len() ==> prog.blocks[#[trigger] clauses[o]].code.len() > 0\n            && prog.blocks[clauses[o]].code[0] is Resume\n", "        0 <= o < clauses.len() ==> prog.blocks[#[trigger] clauses[o]].code.len() > 0\n")
