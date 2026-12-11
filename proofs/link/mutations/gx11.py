# DESC: `s_task_facts_of` does not join the list `uniq` to the tables (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/vrules_link.rs"
sub(d,f,'    &&& f.uniq@ == Seq::new(t.vars@.len(), |k: int| t.vars@[k].uniq)\n','')
