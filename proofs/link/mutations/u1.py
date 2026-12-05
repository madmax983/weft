# DESC: Wildcard places: `spec_below_at` and `below_at` kill a wildcard group only when the mutated group is at or above its base, not below it (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"        spec_prefix(m.path@, p) || spec_prefix(p, m.path@)\n","        spec_prefix(m.path@, p)\n")
sub(d,f,"    if wild {\n        eq\n    } else {\n        ml < len && eq\n    }\n","    if wild {\n        ml <= len && eq\n    } else {\n        ml < len && eq\n    }\n")
