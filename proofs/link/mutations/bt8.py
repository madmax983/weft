# DESC: Input link: `thm_input_places` does not prove `s_step_alias` of the tables from `s_step_alias` of the `WFacts` (proof only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/input_link.rs"
sub(d,f,'        if crate::w0301::s_step_alias(w, p, q) {\n            assert(s_step_alias(t, p, q));\n        }\n','')
