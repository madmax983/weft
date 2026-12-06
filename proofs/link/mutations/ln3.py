# DESC: Effects glue validation, linear uses: a use of a linear value need not have a node that takes the value out of the slot (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""        &&& spec_lin_use_at(blk, at.first as int, at.len as int, s as nat)
    }
}""","""    }
}""")
sub(d,f,"""                    if !find_touch(p, b, first, len, s) {
                        return false;
                    }
""","")
