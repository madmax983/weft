# DESC: Held link: `lemma_cell_inv` does not ask that a load reads the root (a slot trace says nothing about the cell of another root).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/held_link.rs"
sub(d,f,"""        spec_home_is(homes, held, x),
        spec_load_root(b, x),
""","""        spec_home_is(homes, held, x),
""")
