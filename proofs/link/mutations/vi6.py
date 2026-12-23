# DESC: Store variables link: in a fact trace, a store through a variable can write each root (`fact_hits`).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/stores_link.rs"
sub(d,f,"        StoreRoot::Via(_) => spec_facts_change(rows, map, s.node as int, x),","        StoreRoot::Via(_) => true,")
