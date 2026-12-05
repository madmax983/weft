# DESC: `spec_place_within` and `row_covered` drop the root check: a `muts` place of another parameter covers a row (link only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/summary_check.rs"
sub(d,f,"    p.root == d.root && crate::places::spec_within(p.steps@, d.steps@)","    crate::places::spec_within(p.steps@, d.steps@)")
sub(d,f,"        if r.place.root == d.root && within(r.place.steps.as_slice(), d.steps.as_slice()) {\n            assert(spec_place_within(r.place, s.muts@[i as int]));","        if within(r.place.steps.as_slice(), d.steps.as_slice()) {\n            assert(spec_place_within(r.place, s.muts@[i as int]));")
sub(d,f,"            if r.place.root == d.root && within(r.place.steps.as_slice(), d.steps.as_slice()) {","            if within(r.place.steps.as_slice(), d.steps.as_slice()) {")
