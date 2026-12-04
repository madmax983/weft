# DESC: `overlaps_wild` compares the places, not the outermost wildcard bases, outside a one-place wildcard place (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/places.rs"
sub(d,f,"    } else {\n        spec_overlaps(oa, ob)\n","    } else {\n        spec_overlaps(a, b)\n")
sub(d,f,"    } else {\n        overlaps(oa, ob)\n","    } else {\n        overlaps(a, b)\n")
