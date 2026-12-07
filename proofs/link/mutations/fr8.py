# DESC: Cover: `has_key_indexed` does not find the first key of the diagnostics.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/verdict.rs"
sub(d,f,'        if hs[cur] == h && same_bytes(&have[cur], k) {\n','        if hs[cur] == h && same_bytes(&have[cur], k) && cur > 0 {\n')
