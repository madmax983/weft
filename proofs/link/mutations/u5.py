# DESC: Wildcard places: `spec_grow` and `all_in` add the labels to a wildcard source group (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"    if g.wild {\n        g.path@\n    } else {\n        g.path@ + tail\n    }\n","    g.path@ + tail\n")
sub(d,f,"            has_group(d, g.root, g.path.as_slice(), e.as_slice(), true)\n","            has_group(d, g.root, g.path.as_slice(), tail, true)\n")
