# DESC: Effects glue validation, tokens: the slot of a token need not be live at the first node of the chain when spec_tok holds (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""        &&& a0.lin[s as int] == (if spec_tok(f, v, n) { Some(true) } else { None })
""","""        &&& (a0.lin[s as int] is Some ==> spec_tok(f, v, n))
""")
