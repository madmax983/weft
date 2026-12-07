# DESC: Row form: `fact_rows` takes `uses` from `rebound_at`.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/tables.rs"
sub(d,f,'        uses: rows2(t.uses),','        uses: rows2(t.rebound_at),')
