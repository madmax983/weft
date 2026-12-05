# DESC: Wildcard places: the anchor of a result on a wildcard argument is not a wildcard group (`spec_anchor_one`, `anchor_one`; spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"            ga.path@.subrange(0, ga.path@.len() - up),\n            ga.wild,\n","            ga.path@.subrange(0, ga.path@.len() - up),\n            false,\n")
sub(d,f,"                    ga.path@.subrange(0, len as int),\n                    ga.wild,\n","                    ga.path@.subrange(0, len as int),\n                    false,\n")
sub(d,f,"set_below_at(gs[args[k].0].as_slice(), ga.root, ga.path.as_slice(), len, ga.wild)","set_below_at(gs[args[k].0].as_slice(), ga.root, ga.path.as_slice(), len, false)")
