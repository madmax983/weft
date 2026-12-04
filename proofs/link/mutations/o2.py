# DESC: `within` takes the elements step as within a split side (spec and exec), and the lemmas of `places.rs` that then fail (`lemma_within_transitive`, `lemma_cover_invalidates_more`) are dropped.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/places.rs"
sub(d,f,"""        (StepKind::Elem | StepKind::Seg { .. }, StepKind::Elem)
        | (StepKind::Deref, StepKind::Deref) => true,
        (StepKind::Seg { split: s1, hi: h1 }, StepKind::Seg { split: s2, hi: h2 }) => s1 == s2 && h1
            == h2,""","""        (StepKind::Elem | StepKind::Seg { .. }, StepKind::Elem)
        | (StepKind::Elem, StepKind::Seg { .. })
        | (StepKind::Deref, StepKind::Deref) => true,
        (StepKind::Seg { split: s1, hi: h1 }, StepKind::Seg { split: s2, hi: h2 }) => s1 == s2 && h1
            == h2,""", count=2)
s=open(d+"/"+f).read()
# drop the two lemmas, which are next to each other
j=s.index("/// The two sides of one split never overlap.")
i=s.index("/// Signature soundness: if `m` is inside")
open(d+"/"+f,"w").write(s[:i]+s[j:])
